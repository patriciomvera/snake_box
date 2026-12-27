import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963152) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 105564659515436) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036103) (lf 82472901722126) (lf 14430036103) (lf 14430036103)) (lf 16175194287)) (node (node (lf 1122313) (lf 864790088998453300) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 11006312484) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 16577650871)) (node (node (lf 11745353871) (lf 1135030264486920288) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796967) (lf 138552827412566) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305045) (lf 135253889826896) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 1237141) (lf 100066161770526) (lf 1237141) (lf 1237141)) (node (lf 12685058221) (lf 140753058881640) (lf 12685058221) (lf 12685058221)) (lf 16040911047) (lf 3473729))) (node (node (node (lf 1204363) (lf 819744752982736926) (lf 1204363) (lf 1204363)) (node (lf 57727112241189) (lf 8855392013067104190508) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1153029266276384782) (lf 57729796874249) (lf 57729796874249)) (lf 141303419363561)) (node (node (lf 11342520453) (lf 1008906378532118582) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594819598) (lf 109963377180726) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510330671253) (lf 108862791794726) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 114908697043081) (lf 9297933711458680799248) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 140747891343368) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 1044943972181000248) (lf 1892581) (lf 1892581)) (lf 3277079)) (node (node (lf 10671546511) (lf 8265096195010743402526) (lf 10671546511) (lf 10671546511)) (node (lf 1564855) (lf 108860778528776) (lf 1564855) (lf 1564855)) (lf 132506789388457) (lf 3178833))) (node (node (node (lf 9463472261) (lf 864783491727163427) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580068) (lf 7822284274044454305838) (lf 127554691580068) (lf 127554691580068)) (node (lf 1486246156182241290) (lf 17181081620) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16577880243)) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9298059838636526469184) (lf 12282405043) (lf 12282405043)) (node (lf 135254360342678) (lf 8560226090190170095654) (lf 135254360342678) (lf 135254360342678)) (lf 17249001663)) (node (node (lf 3556941829) (lf 105562780467216) (lf 3556941829) (lf 3556941829)) (node (lf 4362543145) (lf 11141341222) (lf 4362543145) (lf 4362543145)) (node (lf 7047258181) (lf 7674737355146901635140) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 1400995) (lf 8264952085320225423400) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 1153030365385375752) (lf 614467) (lf 614467)) (lf 1941613) (lf 3162467))) (node (node (node (lf 1543626759) (lf 1080958479508570156) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 8265105211006091182126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130855843971214) (lf 108861718052886) (lf 130855843971214) (lf 130855843971214)) (lf 139104664461493)) (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 123158724870216) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007711) (lf 108864805060676) (lf 1007711) (lf 1007711)) (lf 1157563658807279808)) (node (node (lf 30238650327047) (lf 9298167898639304491024) (lf 30238650327047) (lf 30238650327047)) (node (lf 1400987) (lf 107762541953080) (lf 1400987) (lf 1400987)) (node (lf 16443547813) (lf 1153055660595642472) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 125906229436549) (lf 9298113868637915480104) (lf 125906229436549) (lf 125906229436549)) (node (lf 954873085387358340) (lf 114358605185036) (lf 954873085387358340) (lf 954873085387358340)) (lf 9298240007368016167084) (lf 3391869)))) (node (node (node (node (lf 548871) (lf 954842291477176336) (lf 548871) (lf 548871)) (node (lf 127005875314855) (lf 109962706092076) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259987013) (lf 1153012773601722382) (lf 57729259987013) (lf 57729259987013)) (lf 1958119)) (node (node (lf 9740061023700435124228) (lf 13087703092) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763674252) (lf 117659824472116) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 127554355527716) (lf 16309215443) (lf 16309215443)) (lf 974965)) (node (node (lf 44531361898509) (lf 86871082516496) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 8265105231896812109908) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 134155988795496) (lf 6510338135) (lf 6510338135)) (lf 3326217)) (node (node (lf 10067542152) (lf 7822284265248361283614) (lf 10067542152) (lf 10067542152)) (node (lf 1564735) (lf 81372987424776) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 13087522846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 8855446056262632734764) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 82473304375316) (lf 110514274869385) (lf 110514274869385)) (lf 132507057856721)) (node (node (lf 13490069641) (lf 1135014320695902262) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 116560447045686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 134151559610406) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 114852565098911132447113276)) (node (node (lf 1204243) (lf 9297942718657935556624) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 85221546852364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876131) (lf 1062963868517138488) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 1843359) (lf 8855446048566051340318) (lf 1843359) (lf 1843359)) (node (lf 1581121) (lf 134149546344456) (lf 1581121) (lf 1581121)) (lf 1080992019110461608) (lf 3277145))) (node (node (node (lf 10000375941) (lf 1080956280485314600) (lf 10000375941) (lf 10000375941)) (node (lf 127554691563656) (lf 7822320302841473335342) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027415751) (lf 140747420925972) (lf 14027415751) (lf 14027415751)) (lf 8389566579)) (node (node (lf 3020038157) (lf 14227767331) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 131954281152576) (lf 16308953267) (lf 16308953267)) (node (lf 5839167561) (lf 8781695105466144456742) (lf 5839167561) (lf 5839167561)) (lf 17181884606)) (node (node (lf 12147925139) (lf 7896107262643771342864) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 1269816) (lf 516139) (lf 516139)) (node (lf 7315693605) (lf 9002947964452679057476) (lf 7315693605) (lf 7315693605)) (lf 3260711)) (node (node (lf 88253503491431971867082756) (lf 8264961092519480180776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663171) (lf 1153035862943596552) (lf 1663171) (lf 1663171)) (lf 68727060930661) (lf 3309929))) (node (node (node (lf 4764917767) (lf 900815587817930787) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 9298167915131978907694) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 130851950936086) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513980596)) (node (node (lf 96216999387275) (lf 963886879429279828) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 8265096218100487585864) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 134153572876356) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 10256777044238822162438) (lf 8264898036627138740254) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 134148673929272) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 3424565)) (node (node (lf 8412526037914533249156) (lf 95669054717996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 134149814779916) (lf 1630279) (lf 1630279)) (lf 1135039063399366828) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 6715398561535624495238) (lf 9298059827641410191404) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528713) (lf 127552879132686) (lf 4899528713) (lf 4899528713)) (lf 62129856946281)) (node (node (lf 9740205152083120300038) (lf 1080962877555081268) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 25841409253391) (lf 8265096207105371308084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 135250937036836) (lf 1744981) (lf 1744981)) (lf 974905)) (node (node (lf 1225023080250851340) (lf 92368640737296) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855638) (lf 9298239993616737894484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321745) (lf 134156257230956) (lf 6510321745) (lf 6510321745)) (lf 3244303)) (node (node (lf 156134677839884) (lf 8855337962174994251806) (lf 156134677839884) (lf 156134677839884)) (node (lf 4228309039) (lf 7305586267904576503816) (lf 4228309039) (lf 4228309039)) (lf 7584161865) (lf 3293509))) (node (node (node (lf 2483101701) (lf 1008895937332641822) (lf 2483101701) (lf 2483101701)) (node (lf 10920940896786378440740) (lf 8264952088618760306734) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 114912455598217) (lf 8560036929110215540756) (lf 114912455598217) (lf 114912455598217)) (lf 1085498367919587536)) (node (node (lf 1138699) (lf 954868679756505152) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 8265096208204882935862) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7986667591) (lf 936839987327336486) (lf 7986667591) (lf 7986667591)) (lf 141304224653533)) (node (node (lf 14161191059) (lf 8264952072126085890064) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813353) (lf 85221681070094) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892515) (lf 1062977062656868408) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 1843393) (lf 7822194198753371848744) (lf 1843393) (lf 1843393)) (node (lf 175926223028284) (lf 1098953083654176776) (lf 175926223028284) (lf 175926223028284)) (lf 1080992018976014504) (lf 3539291))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 7181033515) (lf 117659421818926) (lf 7181033515) (lf 7181033515)) (node (lf 16040730767) (lf 9003056024455457079316) (lf 16040730767) (lf 16040730767)) (lf 8389566517)) (node (node (lf 95117487743109) (lf 14362001475) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 8855392024062220468288) (lf 31339638579237) (lf 31339638579237)) (node (lf 712777) (lf 13288128568) (lf 712777) (lf 712777)) (lf 17249050849)) (node (node (lf 14295408773) (lf 117657408552976) (lf 14295408773) (lf 14295408773)) (node (lf 1548467) (lf 13959913552) (lf 1548467) (lf 1548467)) (node (lf 15906709733) (lf 8560226107782356140102) (lf 15906709733) (lf 15906709733)) (lf 3309867)) (node (node (lf 99517413531813) (lf 7896107275837910876200) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 78074720927756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104396091627) (lf 3457393))) (node (node (node (lf 11208302727) (lf 1008901984982138926) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 7379562419573154644020) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513271052884049936) (lf 1044917583901818902) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 2023543)) (node (node (lf 10671497359) (lf 1135023665269669972) (lf 10671497359) (lf 10671497359)) (node (lf 134702322458773) (lf 9298167929425630068808) (lf 134702322458773) (lf 134702322458773)) (node (lf 120960373571738) (lf 130855172161606) (lf 120960373571738) (lf 120960373571738)) (lf 3326211)) (node (node (lf 10671546503) (lf 7895981169550786134046) (lf 10671546503) (lf 10671546503)) (node (lf 499765) (lf 936856485035114564) (lf 499765) (lf 499765)) (lf 7986798663) (lf 3359035)) (node (node (lf 25841275035655) (lf 8855220876281263800364) (lf 25841275035655) (lf 25841275035655)) (node (lf 98531217821732469624815622) (lf 8560172032700990390284) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194347) (lf 756694357259911184)))) (node (node (node (node (lf 1138823) (lf 756694358199435294) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 131952938975276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 17181032462) (lf 4899512329) (lf 4899512329)) (lf 1657386792662138960)) (node (node (lf 13490004103) (lf 900827140072210486) (lf 13490004103) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 7379562420672666271798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 140748494667812) (lf 64327135043605) (lf 64327135043605)) (lf 860217)) (node (node (lf 9731956877) (lf 6420241635954756255760) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 936833943771676680) (lf 100617327796375) (lf 100617327796375)) (node (lf 17248821457) (lf 17181884534) (lf 17248821457) (lf 17248821457)) (lf 3178773)) (node (node (lf 1288063580368977934) (lf 123155906297886) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575599) (lf 7305658325498614562824) (lf 12953575599) (lf 12953575599)) (lf 132506789404873) (lf 3260743))) (node (node (node (lf 4630618117) (lf 1135014319085289502) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 8264961095818015064110) (lf 128104447402149) (lf 128104447402149)) (node (lf 936859236700815496) (lf 114359142055956) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577896691)) (node (node (lf 13624254603) (lf 1135012667535679552) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 109964048269376) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 7674728331454972461094) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609204125884)) (node (node (lf 7748434236364146507923) (lf 7896026197850478526480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 85222083723284) (lf 3825655849) (lf 3825655849)) (node (lf 1990851) (lf 1071986461069115448) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 352291) (lf 7822203205952626606120) (lf 352291) (lf 352291)) (node (lf 17248559293) (lf 8560172030501967134728) (lf 17248559293) (lf 17248559293)) (lf 15906726059) (lf 3473761))) (node (node (node (lf 1006706695) (lf 11543273516) (lf 1006706695) (lf 1006706695)) (node (lf 15772000427) (lf 7896161322331974303790) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 7305658333195195957270) (lf 16040648847) (lf 16040648847)) (lf 139104664576213)) (node (node (lf 94567664820362) (lf 15033172035) (lf 94567664820362) (lf 94567664820362)) (node (lf 64324987412501) (lf 8855446067257749012544) (lf 64324987412501) (lf 64324987412501)) (node (lf 794697) (lf 15972810808) (lf 794697) (lf 794697)) (lf 17248821441)) (node (node (lf 1237015) (lf 7896161305839299887120) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 16375832692) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 1153056757825585222) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 125906229469349) (lf 131952670539816) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 91268860657676) (lf 117111478853765) (lf 117111478853765)) (lf 132507057823917) (lf 3449251))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 8265006135112823734324) (lf 130303739125925) (lf 130303739125925)) (node (lf 16175079633) (lf 9003056025554968707094) (lf 16175079633) (lf 16175079633)) (lf 16577880247)) (node (node (lf 11745222795) (lf 1080981571400237142) (lf 11745222795) (lf 11745222795)) (node (lf 1098977826827436180) (lf 131955623329876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794717) (lf 127557308317776) (lf 794717) (lf 794717)) (lf 3514795)) (node (node (lf 14429642887) (lf 8264925058224903012382) (lf 14429642887) (lf 14429642887)) (node (lf 1024061) (lf 1044943975603830854) (lf 1024061) (lf 1024061)) (lf 16577798375) (lf 3350935)) (node (node (lf 56628540203047) (lf 8264952087519248678956) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 9076734909961325903884) (lf 13490512007) (lf 13490512007)) (lf 16175194343) (lf 819744752043212816))))) (node (node (node (node (node (lf 548869) (lf 10939924496) (lf 548869) (lf 548869)) (node (lf 96218610196615) (lf 7822284272944942678060) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 1153003977508569102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958123)) (node (node (lf 22541129293831) (lf 900818886352863267) (lf 22541129293831) (lf 22541129293831)) (node (lf 846771849111306380) (lf 8855337974269622157364) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430150867) (lf 107763145932836) (lf 14430150867) (lf 14430150867)) (lf 135805189939383)) (node (node (lf 6420178585566483398790) (lf 1135039058432458864) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 17181573200) (lf 16980386013) (lf 16980386013)) (lf 3227913)) (node (node (lf 10134659209) (lf 7896026205547059920926) (lf 10134659209) (lf 10134659209)) (node (lf 16980091061) (lf 76974940848136) (lf 16980091061) (lf 16980091061)) (lf 16040911015) (lf 3506497))) (node (node (node (lf 1335435) (lf 864780749256523806) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 9298113870836938735660) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028745) (lf 8560226076996030562318) (lf 7047028745) (lf 7047028745)) (lf 132507192074449)) (node (node (lf 13490004101) (lf 1080963977066709046) (lf 13490004101) (lf 13490004101)) (node (lf 96218744414351) (lf 8265042165009354391606) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 114360350015526) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050675347516)) (node (node (lf 14026940557) (lf 95667175669776) (lf 14026940557) (lf 14026940557)) (node (lf 135801968320663) (lf 738675560435449868) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 1098987168514752568) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 855771350710796430) (lf 9298113863140357341214) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 114358336749576) (lf 12819226783) (lf 12819226783)) (lf 128108474212521) (lf 3211601))) (node (node (node (lf 10000343173) (lf 11275624488) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 7896071250339426730030) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 936830091722686484) (lf 1925323) (lf 1925323)) (lf 16309182643)) (node (node (lf 1140957195) (lf 954873077803057219) (lf 1140957195) (lf 1140957195)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 135254360244374) (lf 8707800042780114944038) (lf 135254360244374) (lf 135254360244374)) (lf 16577847487)) (node (node (lf 5704425477) (lf 7822284257551779889168) (lf 5704425477) (lf 5704425477)) (node (lf 516157) (lf 91269867438118) (lf 516157) (lf 516157)) (node (lf 7047258149) (lf 8560181070686570725444) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 1466531) (lf 9297969753449839362088) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 8560226073697495678984) (lf 680003) (lf 680003)) (lf 68727060930667) (lf 3309923))) (node (node (node (lf 2617368583) (lf 1135001675037114412) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 8855401021365870575662) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 114359276273686) (lf 130855441318030) (lf 130855441318030)) (lf 139104664330421)) (node (node (lf 25840603750411) (lf 16912449603) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 131954818023496) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844770111562) (lf 114362363281476) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3162371)) (node (node (lf 47830836371463) (lf 6715371534432717832222) (lf 47830836371463) (lf 47830836371463)) (node (lf 855787295240175770) (lf 108862053597240) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15369543845) (lf 1153056760107286632) (lf 15369543845) (lf 15369543845)) (lf 3506479)) (node (node (lf 6641602578041397330052) (lf 8265105207707556298792) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 127552744914956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1080994218402152620) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 954842291477438480) (lf 548883) (lf 548883)) (node (lf 100617059360903) (lf 7822320301741961707564) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 9529917454) (lf 40136939708425) (lf 40136939708425)) (lf 16040911023)) (node (node (lf 9740205138888510980100) (lf 954862087988478004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 123157382692916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 129753378816036) (lf 14430134419) (lf 14430134419)) (lf 7986913337)) (node (node (lf 44531361898505) (lf 7822131135164449013776) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 8855401042256591503444) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338079) (lf 135255500439656) (lf 6510338079) (lf 6510338079)) (lf 3178765)) (node (node (lf 1302683) (lf 7896071241543333707806) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 1153002877594271752) (lf 4362592311) (lf 4362592311)) (lf 9076870068535266164902) (lf 3195205))) (node (node (node (lf 1089541) (lf 954852741804097566) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 9298167914032467279916) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 7674521155976508391444) (lf 128107132035271) (lf 128107132035271)) (lf 141303419347153)) (node (node (lf 110512261177481) (lf 12886237248) (lf 110512261177481) (lf 110512261177481)) (node (lf 855780147877691534) (lf 117659958689846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 135251071254566) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304224719085)) (node (node (lf 1543675923) (lf 6715425569931664982032) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 140747891376140) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925351) (lf 1071971067906097208) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 15100797073) (lf 9298167906335885885470) (lf 15100797073) (lf 15100797073)) (node (lf 1441187619047702584) (lf 17180983304) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 8855486620552901755048) (lf 3359067))) (node (node (node (lf 11074117765) (lf 1134999476013858856) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8265042160611307880494) (lf 1400875) (lf 1400875)) (node (lf 14027415695) (lf 1153029266679037972) (lf 14027415695) (lf 14027415695)) (lf 7852679221)) (node (node (lf 3020005381) (lf 14227767363) (lf 3020005381) (lf 3020005381)) (node (lf 16308920467) (lf 138551351017536) (lf 16308920467) (lf 16308920467)) (node (lf 712789) (lf 9003056034351061729318) (lf 712789) (lf 712789)) (lf 17181819070)) (node (node (lf 14295408787) (lf 8265042144118633463824) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 1007672) (lf 417835) (lf 417835)) (node (lf 7852564549) (lf 9076734940747651481668) (lf 7852564549) (lf 7852564549)) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 105564391079976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1153049057083326472) (lf 1728707) (lf 1728707)) (lf 62129722662957) (lf 3178861))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7379517383576880857140) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843385361) (lf 135249997512726) (lf 62127843385361) (lf 62127843385361)) (lf 1135041812513849524)) (node (node (lf 9731956875) (lf 963886881576763476) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 8855392028460266979400) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 17181474884) (lf 1728715) (lf 1728715)) (lf 3227907)) (node (node (lf 10671546515) (lf 7379472335485979164702) (lf 10671546515) (lf 10671546515)) (node (lf 532541) (lf 17180876856) (lf 532541) (lf 532541)) (lf 7047274535) (lf 3359031)) (node (node (lf 8412526040113556504708) (lf 7822203208151649861676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 17181016076) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 1957999) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447522) (lf 116559775957036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 130851414065166) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946257)) (node (node (lf 9740205152083120300036) (lf 1135006073083625524) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 8265105214304626065460) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852433477) (lf 17181212708) (lf 7852433477) (lf 7852433477)) (lf 958569)) (node (node (lf 1225023080250851336) (lf 7822176171160722800656) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104703966975552176150) (lf 9298167937122211463254) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1585320401457348688) (lf 17181802604) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408145)) (node (node (lf 156136825651220) (lf 9298059819944828796958) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309023) (lf 90169080578056) (lf 4228309023) (lf 4228309023)) (lf 7584161833) (lf 3342661))) (node (node (node (lf 4630585349) (lf 1008913529518686238) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 7379517380278345973806) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595131529) (lf 9932570644) (lf 128106595131529) (lf 128106595131529)) (lf 1153054011731837136)) (node (node (lf 1006739467) (lf 1008911880586788928) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 8855401025763917086774) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839052823) (lf 1044926379994841126) (lf 5839052823) (lf 5839052823)) (lf 141304224653501)) (node (node (lf 12013723795) (lf 9297969740255699828752) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 747682760227078164) (lf 3825655861) (lf 3825655861)) (node (lf 1990891) (lf 1071984262045827128) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 123158188507280) (lf 8264916056523206393896) (lf 123158188507280) (lf 123158188507280)) (node (lf 175926223028280) (lf 140746615619592) (lf 175926223028280) (lf 175926223028280)) (lf 7315742763) (lf 3318163))) (node (node (node (lf 13221798021) (lf 819749701120606252) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 123156980039726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040681671) (lf 1153049057888632852) (lf 16040681671) (lf 16040681671)) (lf 7852564533)) (node (node (lf 774698310208405636) (lf 14362894422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339638579221) (lf 9298113881832055013440) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510256201) (lf 13959299128) (lf 6510256201) (lf 6510256201)) (lf 17249050817)) (node (node (lf 14295670933) (lf 123154966773776) (lf 14295670933) (lf 14295670933)) (node (lf 1548459) (lf 15570526312) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 1153035867104346182) (lf 16443580645) (lf 16443580645)) (lf 3326251)) (node (node (lf 95119098552453) (lf 9298059825442386935848) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 81373255860236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507057873069) (lf 3482023))) (node (node (node (lf 13355786375) (lf 1008901980485607470) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 105565196386356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101206729) (lf 1098960780235571222) (lf 15101206729) (lf 15101206729)) (lf 7986798647)) (node (node (lf 11745239183) (lf 1135023667417153620) (lf 11745239183) (lf 11745239183)) (node (lf 846776247694688404) (lf 9298239987019668127816) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810525) (lf 134153707094086) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 12282224791) (lf 8264916051025648255006) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 1044942876092203076) (lf 8389107765) (lf 8389107765)) (lf 7986798631) (lf 3391803)) (node (node (lf 56628003282983) (lf 7084360466799689891884) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736550504384708614) (lf 1153029266142167052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194347) (lf 774708755769425936)))) (node (node (node (node (lf 1204359) (lf 774708756708950046) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 882783596854050830) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792527921232)) (node (node (lf 9731907717) (lf 963870386754863158) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852390) (lf 105565330604086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704470319301) (lf 9003056033251550101540) (lf 134704470319301) (lf 134704470319301)) (lf 1693418338862825528)) (node (node (lf 9731956873) (lf 7379472327789397770256) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 1044920334828765192) (lf 135801968418983) (lf 135801968418983)) (node (lf 140752589652176) (lf 891820483057057848) (lf 140752589652176) (lf 140752589652176)) (lf 3195157)) (node (node (lf 1288081172555022350) (lf 131951999451166) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1581247) (lf 1153012773199069192) (lf 1581247) (lf 1581247)) (lf 132506789404841) (lf 3293511))) (node (node (node (lf 2483200005) (lf 774711505823563816) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 8855256906177794457646) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044945627757707400) (lf 127553281785876) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662547)) (node (node (lf 11476787339) (lf 1135014321366990912) (lf 11476787339) (lf 11476787339)) (node (lf 7717953587) (lf 7822320312737077985344) (lf 7717953587) (lf 7717953587)) (node (lf 135804116066455) (lf 1153029267886997542) (lf 135804116066455) (lf 135804116066455)) (lf 1153060608667254972)) (node (node (lf 1220629) (lf 8264961079325340647440) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 10403102742) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990819) (lf 1099008059235991608) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 417827) (lf 8264925063722461151272) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 1153029265873731592) (lf 140750441922748) (lf 140750441922748)) (lf 16040943819) (lf 3490145))) (node (node (node (lf 1543577607) (lf 13087637548) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 8265096203806836424750) (lf 11745452171) (lf 11745452171)) (node (lf 130855844004038) (lf 8560036930209727168534) (lf 130855844004038) (lf 130855844004038)) (lf 139104664576181)) (node (node (lf 94567463469188) (lf 15033983072) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638464533) (lf 9298167925027583557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054145634376) (lf 16375513144) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 141304224686305)) (node (node (lf 30238650327059) (lf 8265096187314162008080) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 16510050422) (lf 1564827) (lf 1564827)) (node (lf 15906676933) (lf 9003056057440805912656) (lf 15906676933) (lf 15906676933)) (lf 3506477)) (node (node (lf 99517413499013) (lf 138549740404776) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 7674593209172499939340) (lf 125907571875973) (lf 125907571875973)) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 11208417415) (lf 819754099167117364) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125901) (lf 109963242962996) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206673) (lf 91270471270436) (lf 15101206673) (lf 15101206673)) (lf 135805995245751)) (node (node (lf 96217938911367) (lf 1135024762163740739) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 138552693194836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369941) (lf 129756331606096) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 14429905047) (lf 98966650126366) (lf 14429905047) (lf 14429905047)) (node (lf 12953559221) (lf 140750777180230) (lf 12953559221) (lf 12953559221)) (lf 15638257863) (lf 3375425)) (node (node (lf 88859811120685952419553314) (lf 100067101294636) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 127008023060679) (lf 1153035863212032012) (lf 127008023060679) (lf 127008023060679)) (lf 132507192058031) (lf 864780748316999696))))) (node (node (node (node (node (lf 155655) (lf 9664225296) (lf 155655) (lf 155655)) (node (lf 127005338443943) (lf 8265006130714777223212) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 16040943791)) (node (node (lf 40133315338247) (lf 900818892459933748) (lf 40133315338247) (lf 40133315338247)) (node (lf 1062952877763674276) (lf 9298059832039456702516) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309199059) (lf 108862657576996) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398)) (node (node (lf 1187857) (lf 1135039060579942512) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353237) (lf 129757942218856) (lf 16980353237) (lf 16980353237)) (lf 3260681)) (node (node (lf 1237129) (lf 8264961087021922041886) (lf 1237129) (lf 1237129)) (node (lf 16980091053) (lf 1152998479547695112) (lf 16980091053) (lf 16980091053)) (lf 16577781959) (lf 3522881))) (node (node (node (lf 1597579) (lf 10603487262) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 8265105209906579554348) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455614661) (lf 9076734911060837531662) (lf 114912455614661) (lf 114912455614661)) (lf 141303419363537)) (node (node (lf 110512261111941) (lf 1135007172595253302) (lf 110512261111941) (lf 110512261111941)) (node (lf 131403384971407) (lf 8855337975369133785142) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269653364932) (lf 127554489745446) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14020088513050675216444)) (node (node (lf 14026940553) (lf 7822203192758487072784) (lf 14026940553) (lf 14026940553)) (node (lf 855784546461073558) (lf 10403020812) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990885) (lf 140750776483896) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 1302673) (lf 8265105202209998159902) (lf 1302673) (lf 1302673)) (node (lf 1564847) (lf 127552476479496) (lf 1564847) (lf 1564847)) (lf 132506789159081) (lf 3244369))) (node (node (node (lf 11074084997) (lf 1008898686447255592) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 8265006131814288850990) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663115) (lf 1044916484390191124) (lf 1663115) (lf 1663115)) (lf 1108019665060905138)) (node (node (lf 3020005387) (lf 1135017068199903304) (lf 3020005387) (lf 3020005387)) (node (lf 16308936883) (lf 117660629778496) (lf 16308936883) (lf 16308936883)) (node (lf 1108003719927611542) (lf 9002947947960004640806) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17181884654)) (node (node (lf 5704687637) (lf 109960827043856) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 882796796832153638) (lf 499755) (lf 499755)) (node (lf 7852630117) (lf 1153030369411907652) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 1351717) (lf 100066832859176) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9002947931467330224136) (lf 1614019) (lf 1614019)) (lf 62129722712109) (lf 3342691))) (node (node (node (lf 4764852231) (lf 1135014320024813612) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 9298122879135705120814) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 127553416003606) (lf 1712209) (lf 1712209)) (lf 134705544077493)) (node (node (lf 25840603750407) (lf 16913031292) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 138551887888456) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 127556503011396) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 47832447049751) (lf 7084306415907579953182) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 114359611818040) (lf 1548349) (lf 1548349)) (node (lf 9003074085041038983332) (lf 1153056760912593012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3277107)) (node (node (lf 8412526040113757855906) (lf 9298167911833444024360) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 129751768203276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1135039063399415980) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963877532305375248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8265042159511796252716) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 108861181181966) (lf 5436416071) (lf 5436416071)) (lf 1958063)) (node (node (lf 79791760605864921497911300) (lf 1008905283517022260) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763625100) (lf 131953475846196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 130852890460196) (lf 16309182611) (lf 16309182611)) (lf 974953)) (node (node (lf 44531361882121) (lf 6641584550441164013584) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 8855446078252865290324) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6376054815) (lf 17181769832) (lf 6376054815) (lf 6376054815)) (lf 3162383)) (node (node (lf 1269907) (lf 8265006123018195828766) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 6124994647185017716744) (lf 4362592303) (lf 4362592303)) (lf 1908841) (lf 3227973))) (node (node (node (lf 872488965) (lf 954870333990141982) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 9298239971626505338924) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 90169885884436) (lf 128106595147913) (lf 128106595147913)) (lf 141303419314385)) (node (node (lf 13490266249) (lf 12885450816) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664260774) (lf 123157516910646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098999269653250196) (lf 17181229094) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224719069)) (node (node (lf 3422740499) (lf 98965710602256) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220062870) (lf 747682759824424974) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 1098992666072973368) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 1581201) (lf 7379472340983537303592) (lf 1581201) (lf 1581201)) (node (lf 1441187619047702584) (lf 936823494652919816) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1049465172316979368) (lf 3391835))) (node (node (node (lf 13221601413) (lf 1135014319756378152) (lf 13221601413) (lf 13221601413)) (node (lf 3154485291) (lf 9298059828740921819182) (lf 3154485291) (lf 3154485291)) (node (lf 16040730823) (lf 1153030366190682132) (lf 16040730823) (lf 16040730823)) (lf 8389566565)) (node (node (lf 9887652990688889487364) (lf 14228676692) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 7896161332227578953792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510272585) (lf 1153049059096592422) (lf 6510272585) (lf 6510272585)) (lf 16510730430)) (node (node (lf 117110136283283) (lf 9298059812248247402512) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751533025017898) (lf 13154607172) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852564517) (lf 1153035866970128452) (lf 7852564517) (lf 7852564517)) (lf 3457321)) (node (node (lf 88255274414891845003001860) (lf 7822284270745919422504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1153055654153191432) (lf 1613893) (lf 1613893)) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 100067638165556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192721) (lf 17181098006) (lf 62128917192721) (lf 62128917192721)) (lf 1103514964915290292)) (node (node (lf 96216999387271) (lf 1008922877850550356) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 9298113886230101524552) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728667) (lf 114362497499206) (lf 1728667) (lf 1728667)) (lf 3260675)) (node (node (lf 12282159251) (lf 94568603549726) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 891820488761327684) (lf 8389140541) (lf 8389140541)) (lf 7449927751) (lf 3408183)) (node (node (lf 1368103) (lf 7895990184446622285868) (lf 1368103) (lf 1368103)) (node (lf 12027664485213765386246) (lf 936825693676175372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 62129856929839) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1134996725959720976) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 117659287601196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 134149948997646) (lf 5436416069) (lf 5436416069)) (lf 62129856913489)) (node (node (lf 9731907719) (lf 1135006070465912884) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810447) (lf 8855446060660679245876) (lf 61026049810447) (lf 61026049810447)) (node (lf 5704818709) (lf 1044925280483213348) (lf 5704818709) (lf 5704818709)) (lf 7852597305)) (node (node (lf 1225023080250834952) (lf 8264898028930557345808) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407757334) (lf 9298240000213807661152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305041) (lf 17181818990) (lf 15101305041) (lf 15101305041)) (lf 3457297)) (node (node (lf 156136825651212) (lf 116558836432926) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228243487) (lf 1153011673687425032) (lf 4228243487) (lf 4228243487)) (lf 7047028777) (lf 3162439))) (node (node (node (lf 1409392645) (lf 1080953531370700830) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 7822239238048180518958) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035209) (lf 107762072190996) (lf 128107132035209) (lf 128107132035209)) (lf 1153054011731804368)) (node (node (lf 9597722763) (lf 1008913531800387648) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 8855446061760190873654) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7986667543) (lf 1098969576328593446) (lf 7986667543) (lf 7986667543)) (lf 1153060609204256988)) (node (node (lf 14161207443) (lf 100065222246416) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 10403086356) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 1099005860212703288) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 303139) (lf 6715398561528040243240) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 7305793433487435923464) (lf 175926223011896) (lf 175926223011896)) (lf 16040960235) (lf 3375457))) (node (node (node (lf 7231862348606289805445) (lf 864785697394393132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 131953073193006) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 90170020102166) (lf 13624729743) (lf 13624729743)) (lf 7852433461)) (node (node (lf 79174300680324) (lf 15033172003) (lf 79174300680324) (lf 79174300680324)) (node (lf 29140480991253) (lf 8265105220901695832128) (lf 29140480991253) (lf 29140480991253)) (node (lf 794709) (lf 15570108472) (lf 794709) (lf 794709)) (lf 17248952545)) (node (node (lf 117110136283269) (lf 131951059927056) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548443) (lf 15838961772) (lf 1548443) (lf 1548443)) (node (lf 15638241477) (lf 9003056051943247773766) (lf 15638241477) (lf 15638241477)) (lf 3375405)) (node (node (lf 125905692598437) (lf 116559507521576) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 82472767504396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1008913530592428078) (lf 10134610055) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 7822284277342989189172) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948553) (lf 1153029266813255702) (lf 16174948553) (lf 16174948553)) (lf 7986667575)) (node (node (lf 96217938911371) (lf 1008923977362178134) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574692) (lf 117661971955796) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321749) (lf 135253218738246) (lf 6510321749) (lf 6510321749)) (lf 3449251)) (node (node (lf 14429708439) (lf 95668115193886) (lf 14429708439) (lf 14429708439)) (node (lf 499757) (lf 140750642962500) (lf 499757) (lf 499757)) (lf 6912794663) (lf 3473723)) (node (node (lf 30239321546759) (lf 98967589650476) (lf 30239321546759) (lf 30239321546759)) (node (lf 14430052551) (lf 1153030365653811212) (lf 14430052551) (lf 14430052551)) (lf 132507192090799) (lf 878297594512916496)))) (node (node (node (node (lf 1335431) (lf 783715955963707422) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 7896161321232462676012) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047094345) (lf 1098956382189060110) (lf 7047094345) (lf 7047094345)) (lf 132507192107241)) (node (node (lf 92918464454789) (lf 963877534855512118) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328842320922066958) (lf 7822284278442500816950) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 117112149942421) (lf 1153049058962374692) (lf 117112149942421) (lf 117112149942421)) (lf 1024123)) (node (node (lf 114908697059465) (lf 94567664025616) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418967) (lf 1071931486360158216) (lf 135801968418967) (lf 135801968418967)) (node (lf 843877) (lf 936856480001851448) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 1288081174635470870) (lf 138549069316126) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292335) (lf 9127264264) (lf 12819292335) (lf 12819292335)) (lf 128108608430249) (lf 3342663))) (node (node (node (lf 4630683653) (lf 783718705078321192) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 7379562416274619760686) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044949476249747592) (lf 129752305074196) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16443662515)) (node (node (lf 13624270987) (lf 13422362659) (lf 13624270987) (lf 13624270987)) (node (lf 3691405331) (lf 7896107289032050409536) (lf 3691405331) (lf 3691405331)) (node (lf 135254360342726) (lf 8560181054193896308774) (lf 135254360342726) (lf 135254360342726)) (lf 1139544861982818492)) (node (node (lf 3556941843) (lf 9297978747454954586128) (lf 3556941843) (lf 3556941843)) (node (lf 4362543157) (lf 85222217941014) (lf 4362543157) (lf 4362543157)) (node (lf 8929278100447367282850) (lf 140753863868472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 1351843) (lf 98967321215016) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7674737322161552801800) (lf 565315) (lf 565315)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 2617319431) (lf 963864884028997667) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 8855392014166615818286) (lf 15772016811) (lf 15772016811)) (node (lf 114362766901390) (lf 10066788374) (lf 114362766901390) (lf 114362766901390)) (lf 134706483601589)) (node (node (lf 94567664820356) (lf 16107044899) (lf 94567664820356) (lf 94567664820356)) (node (lf 64325255864357) (lf 116561655005256) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 16509747256) (lf 778333) (lf 778333)) (lf 141304224686273)) (node (node (lf 47830836371475) (lf 8855391997673941401616) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 16509788278) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 1153049061915164752) (lf 15906676901) (lf 15906676901)) (lf 3359023)) (node (node (lf 125906229502117) (lf 8265096200508301541416) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 9395699724) (lf 125908377182341) (lf 125908377182341)) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 13355901063) (lf 819754092724666420) (lf 13355901063) (lf 13355901063)) (node (lf 103915460010125) (lf 7822320306140008218676) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948497) (lf 9002758795676143108132) (lf 16174948497) (lf 16174948497)) (lf 16577781975)) (node (node (lf 10671480967) (lf 1135024766928781398) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319459988) (lf 123159664394326) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761941) (lf 130855843250256) (lf 761941) (lf 761941)) (lf 3383707)) (node (node (lf 118209782145171) (lf 8264952079822667284510) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 140750776918086) (lf 12953559213) (lf 12953559213)) (lf 15638257831) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 7896026213243641315372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 1153049057351761932) (lf 118210990497927) (lf 118210990497927)) (lf 1974511) (lf 900799095143424016))))) (node (node (node (node (node (lf 286727) (lf 13087408144) (lf 286727) (lf 286727)) (node (lf 100616656707719) (lf 9298023798844391161900) (lf 100616656707719) (lf 100616656707719)) (node (lf 4899528773) (lf 91268994875406) (lf 4899528773) (lf 4899528773)) (lf 16040943791)) (node (node (lf 40134926016521) (lf 12080930868) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062944631225090188) (lf 116560312827956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 114360215797796) (lf 14295916691) (lf 14295916691)) (lf 7986913385)) (node (node (lf 9346855575561) (lf 7379409277394614468624) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 138554572243056) (lf 65424767508503) (lf 65424767508503)) (node (lf 138553499295956) (lf 130857453863016) (lf 138553499295956) (lf 138553499295956)) (lf 3293449)) (node (node (lf 1220745) (lf 105563719991326) (lf 1220745) (lf 1220745)) (node (lf 1135012671898681516) (lf 78074452492296) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 16577781927) (lf 3547567))) (node (node (node (lf 1597587) (lf 10603749406) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 8855401020266358947884) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1153056754067488782) (lf 128106595147973) (lf 128106595147973)) (lf 141303419347177)) (node (node (lf 11342585993) (lf 1135007169977540662) (lf 11342585993) (lf 11342585993)) (node (lf 105015105872015) (lf 9298059833138968330294) (lf 105015105872015) (lf 105015105872015)) (node (lf 990909030104334484) (lf 130853024677926) (lf 990909030104334484) (lf 990909030104334484)) (lf 14020088513050138345532)) (node (node (lf 936828446616682632) (lf 8264925050528321617936) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161190) (lf 9396248588) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876163) (lf 1044949469739221048) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 1581215) (lf 8855401012569777553438) (lf 1581215) (lf 1581215)) (node (lf 1564831) (lf 130851011411976) (lf 1564831) (lf 1564831)) (lf 1080992019110461640) (lf 3211609))) (node (node (node (lf 13221568645) (lf 1008898681950724136) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 109962840309806) (lf 127554691580040) (lf 127554691580040)) (node (lf 15772246155) (lf 1098959680723943444) (lf 15772246155) (lf 15772246155)) (lf 2007157)) (node (node (lf 1140957189) (lf 1135017070347386952) (lf 1140957189) (lf 1140957189)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 6510272597) (lf 9076734924254977064998) (lf 6510272597) (lf 6510272597)) (lf 140753999085758)) (node (node (lf 10182981059645083369476) (lf 7822320286348798918672) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 891803996086911014) (lf 516147) (lf 516147)) (node (lf 7315693637) (lf 8560226106682844512324) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 29140078370853) (lf 7822239234749645635624) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9076734907762302648328) (lf 1630403) (lf 1630403)) (lf 68726792478765) (lf 3211625))) (node (node (node (lf 2617434119) (lf 864786796906020910) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964965) (lf 8855446057362144362542) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192777) (lf 129752439291926) (lf 62128917192777) (lf 62128917192777)) (lf 1135041812513980628)) (node (node (lf 9961448974183116652550) (lf 963886874261880867) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 7896161336625625464904) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 129755526299716) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 10256777031044682629126) (lf 92369580261406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575925) (lf 129750627352632) (lf 4362575925) (lf 4362575925)) (lf 7449944167) (lf 3391797)) (node (node (lf 8412490009117514285188) (lf 6715398563727063498796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 130851279847436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135037413930598572) (lf 3473789)))) (node (node (node (node (lf 1106053) (lf 1008895936393117712) (lf 1106053) (lf 1106053)) (node (lf 127005338427527) (lf 8855337969871575646252) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028807) (lf 114358739402766) (lf 7047028807) (lf 7047028807)) (lf 1974385)) (node (node (lf 9740205152082650513412) (lf 1008913530995081268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 138550545711156) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 134151425392676) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986815033)) (node (node (lf 1224988445433233416) (lf 6715371526736136437776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730989123407855654) (lf 9298167936022699835476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 130857722298476) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 82472499068936) (lf 4362592287) (lf 4362592287)) (lf 7584161893) (lf 3260741))) (node (node (node (lf 1409359877) (lf 963877533244899358) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 98967723868206) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 7674593213570546450452) (lf 128107132035269) (lf 128107132035269)) (lf 9445818464107210014928)) (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071952929991475342) (lf 131953610063926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1761367) (lf 891803990382542886) (lf 1761367) (lf 1761367)) (lf 141304224719037)) (node (node (lf 12013707411) (lf 7822230214356251344912) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 10403037198) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892547) (lf 140751447654456) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 1843345) (lf 94569274638376) (lf 1843345) (lf 1843345)) (node (lf 1441187619047702584) (lf 1062924286098341896) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1080992019110232232) (lf 3490139))) (node (node (node (lf 11074183301) (lf 783720896249823267) (lf 11074183301) (lf 11074183301)) (node (lf 3154468875) (lf 116559910174766) (lf 3154468875) (lf 3154468875)) (node (lf 14027382927) (lf 8560226080294565445652) (lf 14027382927) (lf 14027382927)) (lf 8389566549)) (node (node (lf 95117487743115) (lf 14362001443) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 8265096213702441074752) (lf 1482805) (lf 1482805)) (node (lf 794711) (lf 13153894456) (lf 794711) (lf 794711)) (lf 17249050865)) (node (node (lf 12147925125) (lf 116557896908816) (lf 12147925125) (lf 12147925125)) (node (lf 1564861) (lf 13288824902) (lf 1564861) (lf 1564861)) (node (lf 6778560549) (lf 1153049061109858372) (lf 6778560549) (lf 6778560549)) (lf 3244331)) (node (node (lf 88255274414894044026257412) (lf 8265006128515753967656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953868501719538221060) (lf 1153056753664835592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13429734148749317144620) (lf 3285391))) (node (node (node (lf 10134560903) (lf 963865983540641827) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 8264961099116549947444) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1513271053890756680) (lf 936831191234314262) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 1135041811574325428)) (node (node (lf 9731956871) (lf 1080980466318344259) (lf 9731956871) (lf 9731956871)) (node (lf 134702859460757) (lf 9298122893429356281928) (lf 134702859460757) (lf 134702859460757)) (node (lf 1663131) (lf 127556637229126) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 14429642899) (lf 7822194193255813709854) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 891820486613844036) (lf 4094074925) (lf 4094074925)) (lf 7449927719) (lf 3424567)) (node (node (lf 30239724216359) (lf 8264925065921484406828) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736542807803314182) (lf 140746884055052) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129856897071) (lf 734173610343907344)))) (node (node (node (node (lf 1597573) (lf 1135014318145765392) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 123156845821996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 135249460641806) (lf 7047028805) (lf 7047028805)) (lf 62129722695761)) (node (node (lf 11342520455) (lf 864791194952532022) (lf 11342520455) (lf 11342520455)) (node (lf 61026049777679) (lf 9298167918430513791028) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433429) (lf 1098968476816965668) (lf 7852433429) (lf 7852433429)) (lf 958521)) (node (node (lf 79724190736521) (lf 9297915697060171284496) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730988573316399126) (lf 10402988040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17248821469) (lf 17181868148) (lf 17248821469) (lf 17248821469)) (lf 3490065)) (node (node (lf 1302559) (lf 117658348077086) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 91268592222216) (lf 12953575607) (lf 12953575607)) (lf 108807456308923179341512744) (lf 3211591))) (node (node (node (lf 2483134469) (lf 1134996726899245086) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 7896026214343152943150) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747652) (lf 108861583835156) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7718199347)) (node (node (lf 11476770955) (lf 1135012670153392192) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 9298167919530025418806) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 140748628885542) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609204256956)) (node (node (lf 14161436819) (lf 7822239221555506102288) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 9933119508) (lf 4362543159) (lf 4362543159)) (node (lf 1925283) (lf 140753058463800) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 319523) (lf 95668786282536) (lf 319523) (lf 319523)) (node (lf 17248559295) (lf 7674728314962298044424) (lf 17248559295) (lf 17248559295)) (lf 15906726091) (lf 3408225))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 138550143057966) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 91269531746326) (lf 16040681615) (lf 16040681615)) (lf 68727329169461)) (node (node (lf 774698310208405636) (lf 15033720928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 8855401031261475225664) (lf 64324987412517) (lf 64324987412517)) (node (lf 696393) (lf 15838576696) (lf 696393) (lf 696393)) (lf 17248952513)) (node (node (lf 954862087049461892) (lf 138548129792016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 15973179502) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 1153049061244076102) (lf 15638241445) (lf 15638241445)) (lf 3391789)) (node (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 90169349013516) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091621) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1135002774548742190) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 7896071253637961613364) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 1153030366324899862) (lf 14027399313) (lf 14027399313)) (lf 16577880279)) (node (node (lf 10671480971) (lf 1080981569252753494) (lf 10671480971) (lf 10671480971)) (node (lf 1098981675319574676) (lf 123159530176596) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 17181491270) (lf 8389402717) (lf 8389402717)) (lf 3482023)) (node (node (lf 12282159239) (lf 7895990176750040891422) (lf 12282159239) (lf 12282159239)) (node (lf 8389107757) (lf 936857584546742342) (lf 8389107757) (lf 8389107757)) (lf 16040927463) (lf 3522875)) (node (node (lf 30239724199943) (lf 7896017206044386557996) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503794375) (lf 8707800028486463782924) (lf 15503794375) (lf 15503794375)) (lf 16175194343) (lf 810737552788455440)))) (node (node (node (node (lf 1597575) (lf 810737553727979550) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 8265096202707324796972) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 140747018272782) (lf 5436416009) (lf 5436416009)) (lf 141303419363565)) (node (node (lf 110510650499205) (lf 1008906378532012067) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594852366) (lf 8265006136212335362102) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134705007206597) (lf 11140530214) (lf 134705007206597) (lf 134705007206597)) (lf 1007731)) (node (node (lf 9731940489) (lf 7822194185559232315408) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 1098953084124430344) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 140750642249784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211543)) (node (node (lf 1288081174635470862) (lf 7896161313535881281566) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292319) (lf 107761266884616) (lf 12819292319) (lf 12819292319)) (lf 132506789388489) (lf 3244363))) (node (node (node (lf 4630814725) (lf 810740302842593320) (lf 4630814725) (lf 4630814725)) (node (lf 92919873962120) (lf 105564793733166) (lf 92919873962120) (lf 92919873962120)) (node (lf 1044949476249731208) (lf 134150351650836) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16577880275)) (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 8855337980866691924032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211594469526) (lf 1153030367398641702) (lf 118211594469526) (lf 118211594469526)) (lf 17249001711)) (node (node (lf 5704425491) (lf 7379562399781945344016) (lf 5704425491) (lf 5704425491)) (node (lf 3825639465) (lf 11007123492) (lf 3825639465) (lf 3825639465)) (node (lf 1876069) (lf 140753998102584) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 1368227) (lf 7822230227550390878248) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8560181037701221892104) (lf 581699) (lf 581699)) (lf 1071986469458493610) (lf 3539297))) (node (node (node (lf 4764803079) (lf 963864889196724268) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 9298113871936450363438) (lf 15771984011) (lf 15771984011)) (node (lf 130855844003982) (lf 107762206408726) (lf 130855844003982) (lf 130855844003982)) (lf 139104664461525)) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 2097208) (lf 1007709) (lf 1007709)) (lf 141303419248833)) (node (node (lf 47832446984211) (lf 9298113855443775946768) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466523) (lf 2097307) (lf 1466523) (lf 1466523)) (node (lf 16443547845) (lf 1153055658985029712) (lf 16443547845) (lf 16443547845)) (lf 3408175)) (node (node (lf 125905692565637) (lf 8855392010868080934952) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276696404162) (lf 108861046964236) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1135039063399416036) (lf 3375485))) (node (node (node (lf 13356032135) (lf 864790095440904244) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 7896107282434980642868) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353737) (lf 1153012775078117412) (lf 132506252353737) (lf 132506252353737)) (lf 16577781943)) (node (node (lf 11745222791) (lf 1135030262339436640) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 134154378182736) (lf 1024093) (lf 1024093)) (lf 3178761)) (node (node (lf 7896026205551422750854) (lf 7084369466302363254814) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980123837) (lf 1044949473161969744) (lf 16980123837) (lf 16980123837)) (lf 16577847527) (lf 3440961)) (node (node (lf 88859811120682653817520134) (lf 8264961094718503436332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 81373390077966) (lf 15503909063) (lf 15503909063)) (lf 16175194287) (lf 900799095143686160))))))
set_option maxRecDepth 524288 in
private def p28527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c243bc879d07dd0fb61df83ec9cd7181429e4e6989061302733c6390abe14f2732c49507a5398673081688f830f143e04e638092392a2b5c30b0ad5398639087988e0f1ecc383432d8b0a01cc201432b86560d5c196456b836e15aa388c7d50e2115ae2b5806703fd1d260db812b060607fc0b487490e431f3c39042fd83ae055417cc2fd06a20be272fc3f5097936ee03f8dba9cbb17f43624dcf874a373a337c42f0aaa169a335c1bd0096078a2f4c66f0a4a19aa2f2c5e90a4617923f3c7e70eb31f4c3ac4e5b88c2116c05e81029cb3093414f449d893a13c272bc6390cd1356e1ce83249a57395c6958e571a4d34ae34b8d5a8f2b349c69586111a51072e3ed879507dd00de0da803704d6072a72bc6990d2634b272ac0b50205035e05a80d69ca718e43364cfd99f633f43088cf89ca306fc10cc5870431393e1cc8dd08eef0d343c387768edf1f643b74e4d850a0a3412b80d49c9702d406a4e49831e0352707c4850c89342e7078d0a9c8f070412b80289c77017c71d4e45860a07fa721c01d0a790fbe1df83ee9c830b041b14e3f837e160c29e4e3d8e8a1bfa499c06d1c5124be71e89330c9e24ba71ec6510caa257a39ec08d0e7a1f763ee87009c770efc1f78e39811a38de3ca87db0dfd38d6306810308b938ce29e863f09e138c62bb85a89b6b0d343bd87ed0ee1073e0da8db5039d1f5e1c683ac8deb1bd43eb43d1877a0f421f5c3bf07d538be3ed87949c5b06d40e546a38d3a1a8a715c69d06e61a8a31dc63b09e138a612a80bb0205389e33186b89c4b05d40d140dd874e1b2a06cc0d900220372711c6810d91379e1c68de69c43197c32c853c9c3f144c1d88e1d8f761ef43c14e1b87361b2a70cc4970325385e22186030d960d642df4e158d721aec31c85590a79384e02883e08dd31c04373c00d0dd21b9a708c4bb0105342e66a86911a15383e34c868d19b9382e1d286cc9c03155c11c85aa9bff150c0e5400787421b1a002c005021a016c0038c629bc70ca426082c10906055a003cde3000b043402f800519da001402e805f000e3282679c49b093e13c2153c50f0365021637e819a800f001402f8059000e3032041c3231bd5001e02f8005169e001c02b810503423834042831f0632020c1b1408588962d3c02b8105034238340bf8021026604d408182a71c01020e0828dff1c1606ca003c1bf000a020c042805f00ae06040bd8c3719a21a6434b8cef19ee33cc2be862d0aa6085c2d38239085e321467082db000d383605d82a30205382e28c8cf69c13154c2d44e0785920d8a6fcc3c7085615ec2014ded85820c9a002c0051bd9379e1b683b0800b379c08680051bf137a66698d018d3233e2002c10d1bce00141918d0119a500166f3810d010a06040024de780b216241e380571bd2379c2014de987ea37a26f1c05b00be01646f143e7878a0f9a702c3c5037a014c0144e0385d20bb41b14e0186c613c428a81b31bff0ee467b4ded821a01746f68ca29bfb15541ef4dfb8ab60f7a6f6c05d00b237b26fcc0570b120f1c6718cd31bf233e42138403097634063488d008e371f7438d4df98d32334a6fbc37b036537d622484b909e137ce2b1805307c51e463d987909be314640d94def8fba1cf26f6c44f180d37ae31c86848e8704bc1b146f38de61d0a05fc18f017d371608281b2800b017402f8057001200140008ced194630e466981bf0b12125410b869919f208e4643854f05b637141e94de980ba016402b83c7089e301c6058589080612ec3488c169bcf113c2158c0b0d3230423d4c7cf0f5137960e980289bc3113c6f04dd789fe13e4515472f9bae1cba37ec72f0dfa1ed42894de398c2113c6004de1889a0ac26efc2190b06161c3664ddd8b0e085a6edc1bf0431376608082b09baf1fb43da4dd5829605440144dd396a2113c5a74dd184aa0ac26dbcdb70a25373e30686ca9b9b06fc2c482189b971b3c36b8ada9b93372436886d5160d37265818dc78d9e2c126e2c1470f1f1e3c38ec7cf0e39370e31c86669b831e9c26d4dbf8c56189c67c4dbd8fba1e2a6ddc589042d36e639287b68eaf1f8c3ab4db78fc21eda003c009000e00042a783d1039a36d63c887b30e8136ce1be8da68f4f1e2c3ee87a68e4f1da43ec87269b6319441b986a49b5f095415645b18af2169a2d7c5af0a4216c26d6c28306c6071415b82e29b571cac3f447d1818217046d346f78dee1f426c9c3751b25368e1b88da29b5307040e183629b4f09541444d858d3a36126d2c6fd0ed60c426d1c69d09fe19443524da18716361a6cfc6f70e2a04426cec77d0e4b1f8c39247179b160eb237cc6f90e2d366e0e8838105051d9e3f187669b330f241e584f09b2f04ec32384a89b2b17341394d9389fe17343534d918582363e12a838106c5363627f81929b171f843be4a33871a0e2c5194d898d7e33726c3c2b90621361627f86a48f83157c1f247858e761d163ed87448df71bec3c246e58dca1f0428f47618fa61d823aec7ed0eb9360e24184a89b03075c12247e18fc61f826bfc38f076235f60cf8d7b8ef635e63f6872e8e6f1ef439b4d7787020a126bac38d1ae70dac1d880c91ae31e0c0ca872b8df21caa6b7c0c9032a04441dac7250fc61c4a1d9c3b506860eca6b6c4f906d6064a6b5c50b071e06726b4c5bf06c213c26b3c44308b5) (ReplayFast.packedGroup 6 0x13c0f14b9184020aaa5c6cc59172201ac0348b8c972331645cc80671721316602d805d00be316271bc05d082215d40478e3707e13cfe2ab8f3d808a079a6efc42d1bbd3ce62a98f389d5f19b433382c11d5d04be09782cc855301dc1544f2b9e56023a79dc75f053d3ce62bb86210b513a867508e6c9ccb00bc755878b1cc9152e24c854a9c07004405d8e0303d1364e03b8d929e0700bc20c8f028e7f158c39f463d86c618f41664f378ac6014c77f4f358e0e0222799c04d07c13cc62b1805307cd3cbe0168e3a84c309841b14f2d8b7a0982756c02d00b23ab2795c00500013ca62128df28e7f014c1f241cd8e7e0732747c4251d1d072e0e5873a8f8301443e04f198aaa3c62793c45509e13c8e16e8f229e4b154c2d34e3d8ade00b40838e3c9e4715340e64f218a9e0f4278fc56d005a043471d4f1d82a60bda39fc73f028d3c6e2b7805d021638f614b808d1c7a07f278cc42707c53c5e2c482149e2b15b402f802d021a3c4e1f7870b9c6e022a066c6e30e160332788c067060607fa787c56103d13c361c08da69e17054c6c14f0982de04e2783c48309e13c1601f854f1e060b6c379c7930de60732781c49507a53c06259840d07e139ce2bb8e729dff085c10a81e91b22079a77ec35905113bee0238431015d3be62b181e69d6f04ac0598035077e3adc7484ef780e610b4057473f8e3a1cfa77ac047086602ba779c58901e60852154c2a90b06376a6c9c2a91b251236246864102713a460348e909de30e5c1dd4eef8eb20d32776c2c105e53bae2c382149dd30b247074ee784ba14f2772c2b106ba096c01481391dc713ac22f4ee189de117276fc4a307cd3b7629585de9db715dc2a8861d0b513b666de803d092a0f3a76bc5531d293b561d083629da7140c35a47db8fb6146a768c7251ad93b3e3b987229d9b14042534ecb8d7e3232764c15d0dcd152e2a583d29c3338640734ec799123afe34c8c809d031e643908e8a9cef02e406a471b8e361c7a739c6210b4d39ae11d8071015d399e16381389b2b36546404e198e221baa6ffc23b0b551f0625187c09bbf01cc3f14dcb8aaa0f8a6ddc5410b2d36c62ad83e29b4313ac22e4d959912089463d4d938b0608526b7c71d00191fb62c484028fc715ec20147db89ce11723ecc06b1ced1f5627c8e188fa715fc73547cf885239ca3e2c3751add1f0e0358dba8f7b06fc6ef47bb86ee36523d9c3c51ccd1ec60da8dfe8f5f1b546e546a98d3a1aa20e4c1b5039107360da81cc879f0ef41e743d5877a0f523d6c32f1b410fc61df83f083fb06dc0fe41fb836e07ea3d5c69d1b251e9634e8db08d4b1a7435243f3877e0fca353c69d0d4d1e1e20b8ebe8e731e1c39c472d8f0e1cb23b2c7bd0ec91de63de87ba8ddb1de437646f18ef21bc2384c7790e111bbe3d986ee8f371ecc3cd474d8fa61d3238ac7d30e291da63ec87688ea71f8c3a947518fc61d423b9c7ed0ee51dae3f6876a857f1f3c15f44418faa11023a7c7d50e9d1e7e3ea87a48dc71f6c371451f8f8a147a3bac7c30a3d138e3d884e28ee71eac27147658f5e138a3a9c7ad09c511063cf8440869b1dd41a647518ee60d3215fc765057d094e3a882528e9f1d3c12946ed8ea6094a006c6ed00191bae375800c8dc71b8c00646ef8dde0032378c6f10019178635585590bc139e60358e78865b0f1c196454988223a0201bc549006d38960c58e249c270f147094dfb878a37ea6fec3c51bf938062be8e009c1b01dc7064139831a04e2130c1c104c108560df8214842706fc10941eb837a07aa0f4c1bd03d107960de81e483cf06f40f34211837e08421f0c3c507c1100e1e38402859b070c166448f8796123a0f1c1bd03c5068e0c581a29b0b0de46c243e3878a0f8a1efc3c507bd377603d8ddc9d3f161474f4e238742388a6e6c07f1b9937ce1e28df29d8b120c25e4ec382d600a2146c71b028d0a1e143835305193b06273845e9ce7011c1e38e729ccb105c7324ebf807a399275ec5b50bbd3aee2ad8e8e9b230e746c84eb98b6a359a6eec1bf0646377275bc6e70f2d3ad627584c49ccb0ef42a08e649d6736741d54e91877e3a42250c02102ad1276250849c9d6306dc14b81fc87a70ef41e941ff836e07fa757c38306c53ab6083808c843301ec0df8323043139fe2ac8e7e9d5700bc0474ea981f200a2753c0b909e13a962db84f09d4718347054ea18f16023a74fc3c700fa12ec201474980ce1d2274ec17b06553a6e1e28555008e0f8a386c7db0e191dc63f6877106993a660958495007a051a6ddc4b31b7539c62da861d0bc536ee1df82230aea39c41818e78895b06fc6dd44ab895613942564e9786fa0a0a1f2c3c507c939c673883f09d2b15e42d44e9389d612f2748c4b307e13a3e1e2804d07c502460db80909d1b15542d44e8b825605a2744c52f0a6200a2738ce710f353a1e1e38551009a109c1f14e85896e13c2741c04901a93a0602f85709c8b0c6c19083628a3b147471d4217837e085a049c57b084e15542d640918ae63912000c0910002024a737ce6f0bbd39fe31c86ab0ccd39f639287308fbb09741b1478b8fba1e2a73dc0331cd939e60db857503fd39de1df81b70aea07fc1f88e7585fe12bc3424571877e15c425883f09ce7157c1f14e718f661d2a2f0c5e11cdf14cc3334e6d877a152c24983d28f3b)) (q (ReplayFast.packedGroup 6 0x62c6f84d6f9ade051a5bcc57507e51d262ba87488f8700dc1b0835b09da2c943e18b2f020e2c5c037807100e62cec1558b4f097e12cc4c1cb4116760d6c1af818b16920c94181898301c228da3e1c06d00f201dc03a8b17169e2d0459d84110f862d225b9cb73082e2de25b9cb6d081e2dca5bcc40716f138e62938529005138de2ad804708620f8a702c3c708b537fe30082ac9bc306f402280289647236c29e49b981e6049a42dc17b03111c2e018802d164516ae0278fce8a87017c71c854881131c0404443d18b6a38fa01bc03716a61a645a4411d878a0f1c21d409d9b622d3201cc5410a862d340298b3e806f00dc0c6818f013a00e401483c5169a14d42a884e909da2d7c31385df0d562d642528493119900e601b81bd06aa0d8414185370aa200e42f1409f831a063c744409d806e2c941b0835b00560f445a6809d0436027c58b8419023a16ac2bb857d0af615e45a082ad169e2d6c02e885b0e1615222d5c6290aa216a208ec09d043600dc08e8551007216a208ec4ef0aee15ec22d409f806e0f4404e821b169a01140218b3506aa0d841418b2509d213b424a84a7023a2d4420a8fdf15ba032404f894e823b15442768629086a16ac2bd8579169e2d6c25e840709622b9a04ec0370aa20d841aa809d0c3a16d408e8b17008a0a0c2f1411d813a00dc2a885b50c3a0f4408e457180be106438086ff1b7a38bc73d857116b218e45ad411d81022d3459284e909da26e42f18b3500aa129c0e9849513a902761e88b4d00562c9404e8b17083204744dcc4190056013c59f8f210f261c24795411d966a3cac76c8700813b0f445a680370aa22c941b0835509d213b4022804305062cd425384951bc218a421a809d0afa37fa04ecb5706c20d6c5a082ad023a2cbc14b89b913d6027406489249bc30f445a68043166a125427684e9094e01145928b5113aa2cfc59a836106aa0d6c1af818f0316027411d82ad16920bcc08182db165e042449643d1806e2c941b0835500a6011c1418b3f162e1e441e8485b831e062c082810702062cba1e8c047162e00ac42d83d10afa15ec2bc8b41169e2d6c2588e3690b7011c58b8551080a10bc2138b51169e3c547388b5687a3011c58b8053167e0f44314866e87a300ac5a8810d083e00043808def16be189c7928b591e462d2201cc62716bd00de01c8b55164a0f445a68047162e014c59f802b06c20d6c01b8411083e108c5a78b5116a6113c2bd8de1165e01640838e050436087c10a8b40806f011c58b8053167e00ac3c8885b006d1e461148b4887a32c945aa8039005613a427683cd0a8e0f441358b3f008a013c58b8b35094e106478184950f261c240648f2b0116253c10d805f00ba01645a78b411de62cba1e8c03906aa0d8414483d1009e2cd41e684e909da3cd21e8cb2516aa00e4015835506c20a247ef8b17167e151c5a48229006e1d043c8841907a13f7e59f8043166a3f7c16d8b489fbf0d541af82f313e93cd625384951425381601b8f350e81216e3a087071e55201e208841f16ed04760c7818b023910261e3846280730d541b0828916aa2c9401c8b3f04d63f8a01ccb2516aa0d541b08289031a063c0de8e051fce00a45a6821b078e151c01c8b4f10b60324403840911820f440558793162e1c247ef44098812102c5a9823d162d3f9e0c6818f03ce06f429380289fcb0e3c1d74fe3831a063c42b885b00513f8621484270485047608e81029fbf017c0464e278a0a0e0c7134fdd82a606224aec4d512b93f6e1e583c7097d3f662ad855909493f5e1d78fd58ede1dfa2ddc5bb09e13f4e0e081bf05553f4624184a69f9f0bc40f54fcd84b60ac27e5c5d70ba214f27e4c65b0cc214f27e3c52d0a4219b27e2c4f91f8536e627c8fc3068b36e4289427589d61302138c275068a09c275aceb508c53f0e1ba80c903293e5e1b48f9683d715840f54fc1840608fa159c60d055f0acc1ac82ae9f7f05bc2604fbd81e63eee30082b09f7301e42014fb78daa3ece2ff8fb29f471a047d14a6b867a0cdc5354fb587421a127d9c3a50d953ec63ae82989f5f161c1094fad891604e27d5c4e509813ea603b82109f4f09340f7829a9f4b12b42304fa382f60ca27d0ccd70d56336a7cfc445017d3d6609d8f589f3b190409741e59926344c2ae81e49f37071c137834b05c51f9e2e683770f5603243f34f999d3e11827cbc24d04e51f9e3f382749f2b080c0144f938cea0c427c8c44501d602fa7c7c20b1ab53e3637787749f1719e433f8f898bb2174c29e4f878c8e36127c2c7eb1e91195e1b986570d493dae28183850da20e8435d86c90d9617547b54f53870a3d4a7c0c0d11f013e0e12a80f30c1a0e941584f81819e00a27bfc1d1047d3df616082f69ef71c5c3524f79875a3dde6c586a69eeb07b41874f738ede1cca7a9c5031ea53dc62af83e29edf084c6e6860908c13db62c182129ed715fc70a4f69890e04e27b3c21f19493d4e36d8f529ecb164c30d4f6389fe17043534f6183a23d7c35582849ebf074417a4f5d890612fa7adc3ff0a793d6632382f69eaf07bc1874f5580ee00a27a9c5db0d753d4606081c505053d3e1ae82849e9b120c2524f4b89f6193c3524f498c9e36127a3c39905613d1615c87709e8715f41094f418ac2079262cc4a9094a01446d84b998ab219a429985de83c7) (ReplayFast.packedGroup 6 0xe0c0a9866305ed2c961008d5a962f0da41d54ae789fa3f0a4c1c3a30202068a4a4c2c30e9524e63708dce91d311e444ec45f09ce146a403c0b3006a35ba3ffc39d17211f661d386c8873f05cc1cf83248f6317f406e479d86ba0d440e882848e970ab415880b51ea91d061c08f4f05e91cf61c081d11e9e3d7a385c36d1e951c1e27f81948e03065439687eb0d4d18a623c851a8bc301dc72845718c0614f22a5c6fd033d150e1d381a2868f15641e843158232398a189c315068e0c4a28ec0511dbd109617f8303060e301c60b84218b0e085a20dc42d1d35104e01f854f07a507f603885871e6d072e0c6818f039500b62ac8e6e800300040168b16813b02745bb841516d90276203840d16e100b659c8feb005a392401b402d81322d5427681fd006e1f0c039806f097e00b45a98b4f167602742598948813b2dcc71b841d16a100b60fe803716aa00b4039809c83fb3fac724409d89de01b4231408d80ee040a01cc01f1c8500b62a8861d0aee169a000c03916a22d542098001169e0274274808d0f862c940168f1f0a86201c5ab408d96aa104c0008b4f013a017c274818f0e96036c72482630502041459f808d0e0237bc28e8e2c80732d542098001169e027402f80390aa213a40c7862903fa2d342a58033169e017c27680370f8602342a186ff0ae22d6c3a28e2f0af21f642d48b41040e01ec25f868483fb10bc6d8409d880a102c04e400188262d54000841f08322d442128b4c8003106c03c8b2f078e104c7f1807d16762d0402e81b7010213a40c581fd0f862c94000802d016638f43808b57089a049c20083f91292241c3ff8ec883fb106c1e384131fc601e45a0805d007215ec5aa84e90e963a1c0478b4d0e021bfc6de87451cda07f45ac8b570c3a0fe4792441b878e104c7f18b4100ba00e42748b55031a063c01b80290e963a1c0de8b4d167e153c20c808f0e0237bc3ce8e2c8827003c01b804d169a1064007803700922cd40258b3f009a2d342748f05169100e65aa84130072101475d841a807300e45a941cb837a012c0144039882600e40e5842116aa2d345a8855b1d1d108620984e916aa063c210800f00ae152e72480db020a098c140854a8843108401c83c7082613a45a0805d0bc201247328b348bc313a40c6818f1c9200a406d8105037a098c2a5c73d167d108601c8413039610842268b5088430f1c7f1804b01020d841ad84210562092476c442187d2374a0e5c4130072072c210804d009213a45a68b350a962cbc02c8e648a970464274845916ae159c30a8dbb0f8e37bc44e80d8884300e41e38fe30396104c274818f01b63924131810508421ec43a08707011a017402c8119165910865aa818f0841072e209874b16a900e62098b550e1616d42748b55031e2d3c02f856903961d2c04687010e0e36f46f787c9113a036c026804900722d3459a859707a6152c307849116b21784755489d89d22d5413182810f622cfa3a5c18f0e95072e02f818f020a072c01580d4839704140c780d5020a072a385c4130e1604145a7805f1c9200ac0e5c56909d2012c59f80d904c6072c3d8479d84c6036a385c41309d22d540c7870b0e9700ac0188421967e0a0406d441388422d3c01b80570f8613a45a984130ad23cbc2b484130f3a3f3c594470b9de62d3c5a98b570ace38ea2b5c68109891086210803700fe15ac03c800f09d22d5422684250e162d02212c4251b611c2e5ab870b006e015c3e181fd0e961c1c046841b96a6106c5a641fd8ade07f414b8b2e8ad700dc03c807f00ae13a4210844d1e522d5c5a68b41165e2d4c592841b1c79108601b807900fe01f42748b41165e2d4c5928b3b16a200b42108f1b1d5a2d5c37f87450ad6201e5ad86bf16bd1e466db86a689d32d543c884e9162d1e463c88b53045e2d223c8c21b1db62d5c274821b0f22226c58b8037113a01fc5a788e9080a3804314880691d315b4274821b0f22226c58b8b25005a00dc02b87c31e2522765a082231691226e025889a8f2313a458b8791167d1e3e3c78e989137157414081e689d306140c38fe91fd6086c2768ae7127210cc21684bf11362d3c59d84ed09d2129c0c7818d00e206fc01484b311d62cd424a8b4c913713b425f835b06be0c9459d88e906062d3c2598099031a063c44d889d005123a627684e9094e06340c78b33168e23a45a2493984363fac5738b391cd602bc036807316822cec27684bf06be0d6c192836106060aac5a78b2f0966260c49c4ae796622b9c7358071023e00da573cb4315ce2ce608f8095006d2cc659c8b3d031a13a4276818f086610b42538b61097e2d8c474c495096623ac474809900512b9e59e8067036e2ce427680af00da01cc59884bf16c612cc2ba8ae71c6e3aec5b28b29081a3ada573cb3909d213b42538b61092a101c5734fe99fd23fae0078041006d3fa65a98fe9168208945a44fe980e200dc08f8e489c7306340c78e389d570d5427485e50bc6156435c478b831a063c29a8537005115363c58eaa839b153417081cc8f0b1e147164fe786c20d540c780d501b2012c1424fe3831a063c0df807f00513f7e14280d88e7b153c01f873d1c593f3e11780009bc306340c78de09e6b013c7f34f2b89fe3c5e1bc86a69e2b35ec1d74ef396a6104c5a74ed980fe3c5a744c18b036539c61d481b29be3))) (q (q (ReplayFast.packedGroup 6 0xe84160818b1d6e05cc6d4867f0cf2150c81681d1169e0bcc0a4814f02a640c429386669b3f367c39a45cf8b9e4172512d07d20a236ec512507d9b7625ca83dcdbb13dd41e66dd89fea0c305ac7b4503181fa40c271bc1650a1a278e1d588479af606723e6c76b0eba07bc19a90608f97074412046ed92d241444f145cf8b9e3712326c7cf094d173e75b8f290c1e0db41d8877d0fc2173c27f864d0d4d173e794836d07621df43f0867109fe1a9c556836d076241ec1278251069606e42e0877d0fc21c943bd876b04c6183c1b684ff1b0a064c38386470a8a04ec0638e370b9e413c3e583111eae0c3c033812b108e1b8a326c77d0fc21c941c082631b0a1c1c83c864d018616cc37687cd0b9d41ee1b683b1070241e63be877b0d3a2cb483bc2b70ee141d61ca819e9d5328145c88ad881ff03fc7545073831a0b0c6c7507185e641be323813b20db13fc1bc8e63032541ae3b18737033141a61628639169d406607d9018a0cf076c0a782f8848b0744122506598163ea464f505181c20e54736502d873e05cc81682149edf3ea47b74e639b5636125afc7590e5104768288a8b023a2d7c73181b29e7f396c04c843c9cc73cfc794836d1cc60ec43bd876b0eba413c2fe8eb70ce2275c5298aad03de3d5c189834b02b20a64831c0df0a853cfe794836d1e7d413e1a0904ea0c33d5c1a58298a0bf076c72550419f12410429e505da0ae285a82dc6470d490a4e66c8c9f05261dc25afc36d16be172482d8f3f9e7e0ec282dc2c1206f0db481b5059965a1cc25afc3a105820e7c0b981ed0a860ca406f80770cfe08542d280ad16be285c7d88fdd20b13ec61c68de7049a3ec43bd505994b636ec6d5870aa0af13fc6ba8a52a0ab199c17b50538eba1c8a828c11d1516412c0d985ff074a0db475b9051142e380c556505184aa36bc2c38e631f15413e19b89c8a09b0d74156504ba08e06ca824cd9d0761411e0b98982a08b35ec1d850438efa0eca7aacf550682275a820c59f0c6140fe17c8b3d095540f600087c3207317047f3411d86da2a2c49c86e1023a03742e483b10d961df41ab834f1659403e0ac81888b930e341c78978823b1b8481c811d160617242f2900e8b931b0c2e48b02a07705d40d945c99d120e046d4836d1e520ec43be87e1165a337c1b684050b921a5c68b45c9858a0d741c0857f0b920ba481ac5b505091bce1c0835d05ce0a0a08ed0390d861b841608679206a047437987eb0df6379c4f785cd0bca344a379ccdf0bca344c2e689ef071a379c1a0870b0ef626cc50f8d79015a3f740ac817312e603840cc411d85823a241c08da906c609642bf8e8906da101466f811d0b921fac37d8de710ea14f41a08553202e26ea08ec381169e0bd417b81dd030e14f4718811c8b93191c3d986a30d4a17242798d990a7a07742a986f2a06b299c6f3877d0e4a40d481550398dc21f640d9503787621df481ac381165940ce4f7902113fd40c607b8028a05f08643de902d80ee150a815cdbb14510aa615487bd205301ec0d15027972227ba737ce6f051140965568a532042275a811c24b06c540860f78335193d407e19b8984a03b0d741a983611dcd406e1ae835305e9406607a8028a02f07640568248a02b14a4293835d06a6096c17b82f5009e404e0a48028a023097422185e50b7d10261e48408a01f344c66f85cd066e27fa806c2c50c892d1617a82f7009e079a379cc9319be33ac6868b45007e08ac379500b8b9a285a804c6a7200f39ac3f55005874a04046e85003888616fa800c2c300513ffe0b881a29ffb181430583a5031636647fdc3811b1e36a4162853c9ff306040d14ff58bfa3fd27fbc299061206627fac0dd03653aae33f8eaa9fe71be43c14ff18c7e1a127f7c4eb08b53e2e1568f8b05613fb62c286849fd7096c15a4fe9874a19fc33c8ee69fc7013421f4ee79b523b9c1b14fcf871e0e2c4c24f29871a3ca27d1c2af02b207b41894f8b80ee085a7afcd9d07653d561d98f3f8efa1c946dd8a169e6f17f41d08f8b0d993cbe7148e551b353ca61c58a389e430e946e84f1f858a0d8a78dc5250a421a12789cb6d05f53c061b18da904b214f2702c3c91c093be603d87bc9de707741434edf80e20842764c1db050d3ade1d386cc9d5b182c29e4eab8cf214f274dc341066e29bc10089c09d3317ac30c4b7786da2ddc1d94e8f87161c5a743cd850276191c2554e7b8bfe16943184e6f81821c1a736c50d033d39ae37d83b09ccb07443ce82f29cc716945af4e4385820e7a71ec1651c7714340ce4e37870207443ce82fa9c070e2c1d88e018efa1c946dd4dd383b209226ddc4ff1f8536de0b983289adf0fe42304b918f5613fc6d58fc296ef1df43f08b7389fe1a9a5b6c35d05152d962e68d1296c704ec6c64b61838a09c22fcc75d0ef517ce2f985f90a792d7e0568b5b83a209225acc38103ba2d5e12a82848beb17d42fd853c96ab063c70141fd846e07f25a8c3a11f452d3e1c08f5e969b012473b4b4780d23c0215fc1bb057d094e0dc82528ddb06e4376474f83721d3a220c3c108811c1e1bc8706968b00fc790465789f6195a5a1c4191cf514762af851c967b014c77c4b3b847a3cfa59cc4331d351fb603f87ec966b0e9430582051b5d2cce6f98ebb05052cc628c8480965b0de427f87250fc2064c7ac8d849653) (ReplayFast.packedGroup 6 0x27be39890508b7b04a408e89ef020a06cc1b583a107060b040c58173073e03743ec8da906c6150c0f685870bd616f41258d93136607445a784f305e63f2409d887503260e34829829a961b14346bf49ef820a2c3430cc1b307420b041c1818b02e60e7c1b1854303da092c06f836b0c320ec41c68a528c330dac3bd877d0eba1c943ab861913de0e3414c4b0d820a2c340d946ed8dda26ea586c3a107060b040c58173073e36a41b183290b0e09648168b4f0d5a36647e4411d82520b0408e810514d20e845a8836b071a2c4c744909307620e043bd83631af21d7412590909367366470a42358d7a191c34d41299b8e04a411a8dcf183e26ca514c1d705e5287e0eb82f893670ecc3be87250dc20dac44d89b2941b0e9430582ad0b0e3ada4d9c7250c321d5c1c18ff5142e198c0648a0c913704ec0a98193032213f40648a1e8b1b3ffc2a18d991d8508d66e381291b9e1b8412a8381020a08d48278b351b363d843ce81c3058a175435585dd0a7a419c01280d4846b0e9483986e1070204145a481b31b1e36a41628b030b1a08d459a879d0baa1774591458d87020e946d490730cc6054c282906705f2366480c81dd1ffa3c8211ac36b07661df439287810e9a095408289d711b62bdc2c984fd032a064c060813b0b1a08d40d9458d8702426a11ac1c503b60ba479882352032041c60e8499183504a66e38129023a1634794889b06d641247138cdf066e27fc5738ab0913717e455b46198a0a3fd22c6ca5311363ca41b583b10efe1bd43c086f70efa1c943bd86e10b1a0cdc4ff8ae71f86093455884df0c3116363708105169606cc1d389b3055216344ff8ae7049a186455849ef870627bc0648ae70322296c09d8663141b1af417c85c116c116361c1858c8c3341fc3b842a9a05e0aa475b458d993e1864120823f0b1a061c0c282f918ba191c185869a8c33327c5a48b4b020a075c30c8bdd01a6035c05b8c0b06c60a4483b4619993e2d2c0648a0d19aa08f45ce8107021a302c30c81a10bd631741848292941b16342c88247015a28324d9ca6714520934573877120fe2c3244dcf2906d60ec43be87250ef61b841c18105209e2d2c0d98f43193e26cc81980c915ce3f0c0c88bdd0276427433182f9113613cc35e509d94b607bc55849b3937626cc1268ae70ee2277483fc2b716513d0e1d38f6d205e3ada094cdc7025117b633a8afc825304140d985ed03a2086c7a18381023a062c06e87d9074e0aa43388da9160a389c0948c1f866e2ab2094c36b1e520eac3bd877d0e4a294c5568af711aa236c46c84fd032a32dc0fb876b19322dac13182cf0186031c0e4873b0dc604a415e877106220a440958c1f1892053c81845ed9e8641fa128c2510bda0a7a7a1c1051e8606ca84dc28b21331aac17c4f439e520dac1d8877d0e4a1b841c0818b074e36a47a181d1213206540c884fd02762bdc33182f8a133236c0e880c121361aac84c509b83a20e9c8338b4f05f20b0c812509987020a2c1d3835d05e605240a79025a0623fe27a1c11d209e37244eb90250b263d0c66a50978bfa1b2a84ac201073d424e5348a2b16a20e341268b1307621dec6bc875d212341444d58173073e150c0f680df0531423e3678dcea11b053c1794ff595ee2b9c50b4dc7820a371c7fa502793ca07bc5344dc7823a371a7aacdf30955380e02684a692d326ec070896892e726a44b9411d9c060474082904a93532e444d44e03a04e3d541b68a171c062e4455a4fa387ea11821fec17907fa130a4a4c35706ba25227aac11d020a3d547d182c104020e7c0d9508b8e620662844cfcd005141860a982c320c13e8e08e8105204e06cc1b68fa30e521c9439687590efa1fac1d8870b06920e2c55889ff02a636140648647210f09b4842c1c505f13e8e2ff8eb70ce20db483c838b07621dec3b5833702023e8c4c14f55a04e3d52840c1850a8606ca82ec1c32001415e0ba8982a06f0304380502b8fc21c9427f87070d4e03042e08f0ca04f04140d9811d200b18348024ff786ae0bca7f9d02714cd09163f08725070213fc59687070d4e0d741224f8784b20d8a7b1cd790eba3fdc3b84e6f9fe6044a5b1c36d208928960b88ec28b9f01b4057411d8b9e04745b182c116a20db482b85c907621df43928a25204e40aa5b1cf290b9e0db41d8877d0e4a0474815902716c60db479485cf07621df43f0811d0e4a3e1c17c81c520561d5c50b85cd049a09ba2fcc33719bd047608e85f90582172481b45f987420b041c086a103160e7c0b9905d1b520d8c0f685830a8617ac12b902d01be03f40e882f30bf205240a788750051091606085c1051104766e283a7023a037c0d181811e520e041b683b10efa1c943f08f871cde0d7417b411d874e04142e78f63055217ac79486a1059e04741b6908114ce292c23583b10f021c5437b81130c320204043858d048a26ea840c5cf1ec617ac8405083a0923632840cf2906da0ec43bd877d0eba1c943f0829f049639ba7b1c6a10dc20372737c38106da3d8c737507fa09e337a83ec18705f1173e2fe85ce8bf30e3415085f91bcd41ee1c0836305e6076c72345cf8b9e41f41608b5120ae17241b683b10efa2894392907a944b1dec3be8d790e4a289282bc2c1073e05cc0f6854301be41fc82b89eea0ff3ec450b507d8b9e1a846e2905d8702)) (q (ReplayFast.packedGroup 6 0x42bc04f8b5517a22a7a607c185047d2f460828e4303652d565aa81d1047e1c7e0e8808d0702061c38f82f296ab42bc04f8b5514892e1e81881a296ab42bc76d89ce813f0234525809e93773d743424229849215f45d38dda813f08a404681a7013d25a65c38bd1021a303a146c4e708c5027e52983810776301c4b482c1013e0ca41468587042a01dc76c89bb16aa16a4600c62d0c4211825aac381217126ee37689a581c22662376cb870dda302a146c2c10d020a3204fc2c1070201ec0c0816d042a0bcc29781db1c8e027c1b149699db207b41098f6d1f5e08447d4857d00f625a44dd8a390672337433a8eb514c125a64b48b5501c2261475a8339134a19d466e4969939225a46009065060e305a603cedf00e20b048584ba780ee40a25c7cb87170604245d14b898cce0bd25aacb8720ca1bb61178c1084530e041dd822903a208fc3768240968318e42a9853c949707441c083790e3e2d3c1798647027636146d58d8c8e3f13fc1bc835d0f3a366c2e090368ddb07441c080ad030e0bcc17c879d0aa6189c76e85a6884b166c29e422984520b04192842510ea21c4160838102ee06040b682f303b600a40c7907a884b08a404681a7020a0b041928185064e0e041dd8177030205ec0b682f305ee1afc1468425193e336414b8f2e884b077408284250dda2d046038f4301c220ca376c223170e0a5c5d3442596aa040a146d0590dd908a6046828d14a6069c1c083bb084a3c5c4e4898501c2292c74a89851392015c03a8229193e42740c4422993920e041dd871f172e08bc1148ca518f6077436b88a19c6216a444fc5790d991c7e07088a1113e0e04111909d21662e3c5c480c1018e030c09582890dce0d7438f8b2d13de05a278bcf1713ae07bc5cb8c9f180e08bc1148075194a31ec62b81dd060e32ac2bc86d70b5110960d38381020a10944e4898501c2292c6068e95980e2e1c1118c0a981b38a472a8288949713fc1bc839501c2170435387df0fd235e439581991b1a16560ac8ffc884b3b6c4eb428d811a069c040838107760b3c0c28187084a015c036807301320a345258a3913760ce42ca8cd119aa10342d7862d19a52ffe6058c010606301a146cf17181630046038bff181a0c0c09584b3154605a485984d70e3e00d41464425884a294a2b8c6bf098510960c281a707020eec2b88f171816300460384250dae272410e82250d2230146088c1703ba3a5278bc96901c2261476dc1ef0672327a2b8c105011a069c0818011015e0e044998e550506077414485c1017a037c0c3808107763c5c2b88edb085a116a2b8c105020602f40c780250046008483d82c51e7e1b3430485709e7f1afc79f90bd1fd93c5e232811309fe1c4c3f08f16a17b0fd422d50a3a1462e6a85dc5510aa63c4a85cc1dd0aa60bd26c9cddd1b26150a363c5a91c6215e4363509d8276054c84e8f8586f236343968f84a16f01b40578011020542ce38383b5021d42c610a8587030a0ca2813c25920053ff609d8188965f42bc5634b138bd61b2a3b1c0c11ff909161bc824483930104141408da16642bc56d838103920b04813808d0e6f041481e8d90811b0e5c08289ab14d20384046839503da0d8c125829916a21d8c589873720a102360c7808d165d41ae5a48c0b1c1a0d8a813c1c9058242bc56d8397064a24041c0818102da05dc1798f4303961f0a797cb491e5e302a7a1c38106c641ec0a78e469e5f0d8c6e3c0751c5107268578adb039242cc4d58c1d156e279419c838107320eec12a89010dae2c542c98b4919aa371c7c5857d0559371e6e38f391db607743a04c1d956e2794534902701c2304e19c906487e732b47d48c18868f01c477543179e862eca0e4c1c903a20c5c11f820103920b045a781d1215e2b6c082890121660e5c1c083170492154c11f820703da26ac47f8a69072a03847978b2f1f0e0d8c755824b06520a640ac906a862f07441c082c1030e0bca0e4d0b313562adc1c990b703a242bc56d821b120223fc1c08263059e0e6c36b8b15068e08fc12481ed0afa072412a9073050a366c2e085510002371c6c7874b1c9e0adc0a780df1d4619c40c4815903323dcc18b41c9956e29a46e68ddb183a038402b807700f630146068c01170e0c1c0b28031182e072435f873b182638bc2f783f2983b29a46ed80e118390d1e0e88381068e061c05682f905e6154c7928edd0f390d1e0e8890111fe0e04120818701420be4179835d058a0b0c3ce8d9b068e1d2c8588d0aa16f42bc56d8381216b0e6c1dd50b3a15e069c56d50b180e23942857c3a90239371e1d28dc6a15b124c68f4dd984aa37625acc5d916b137661d18dd8941b0e8c2ff8a0d1f1542ae1ae82f2a1530e84340907ea14f368425f50a59f5e3734108807b0985428e5ca8221179542861d382a8a04f409c55b509f8506426e1ae82faa1270db435250918d021b3283fc5fd0d9941de3bd83b2a0a73f0c50b4dd98c023762819c237031140be0a982f89ffb0e045b682f29ff702040c44ff583a20a1a7a1cedf196d3b0e3058e0a9b8f182c3028ffa983f41240c94c1d80ee302a60dc25d20052d867f784be966b110c30185be96470fd421c46199af20384094cf6309c2067a08ecdc70252047449c82c1070604140d985bd873a062c0b9839f06c60a8c2a1411d825204742de81050c31) (ReplayFast.packedGroup 6 0x84a18bc08d062d09c60468a6f156a27fc83c85cd038e09c218bc9f917222a52109caad14a607bc1f9808d216632dc8598213042215f4290800f03d2326418b822d1a6d0fce1f98aaca1931c943f08d8d05be36121f9c3f319bd3dce0b2850d06223dcc0ce43f3811a0cc40d38a3112fa07bc0468a3101c20fca862cc810cd62f72860c5530cd142fe1b6883390660eaa859d0b314de0cec54f50b386620cd453c47278e4e0b92354c4ff06f21aa4383508d8046005406a508b87960f14252508780960124179505b86d209ba815cbdd204740ac6054b2f88c60fd4240408d811a2cba5f7c2f7009e0bd208ec0d9171e2fba046c11d011a40563698dcea0230e641dd4feb8706198c28286bc9f4b367458b4f9f8a5e15fc7f58028973708945cd46a387160eaa133c2670d453e562ab855305f12cee59d82f89f1f0fd48534f63820218041574f359f4a0aba773c5330a561a120f0c1e105f13ab62c386849ab7096c7cf4c17838206fc1564a2981fe421a4b9ccd7190209ac5ee490185e621d40f34301840a0aba046cb2f160a0c0416090c5023a0e641bd808d1ec60bdc17a81811f1e2c946ad8329168a3cd480a8e448603069c18047378c0e3ab2180c11d0c1a42fc864808d20f6240447f811d07320dec08290c5182e086c1808a1f21821f0c5f4902321963e52180c105011a047485f90c920f6305c862837506f625cc55b8393120223fc39b80df1dce092c1518a2917b22c9c5ee830106061d448454ee787320ab410280771d4618e477382c305d203fc05082490aa6404429e4ee787320dec1b1818d0f8603fc0e5908c8e6f24041cc837b05620abc1ae8361040a3a8c31c8ee70ac21cda60bcb15156e0e641bd89e50672164c5ee8cd520b642cc2a98c17029e012c85582aca1970b0c07f473790ea154c39b50c9a17e43145c88b02a1830e641bd80d714520ac285fc37b217d42ce842905aa15f04044c1807b9e5a01ec155509585824252843c2af1f9a082c0144f9586f60e647e982b1055e3f341ae82f70276053c0a48153210e24047ca89e4a10f421c10180291f0a23b2843c64f13b94216024804b05f128a61ae825b01a601245144f2d9e5a0ac282dc0d701a6006412d8fcd1e5b0aac2c18216971f032450b496981763cb2085cb8f12d2041c0858be0a04b03645f54f5b86d20ec2573cd790eba066414c8159135307b419248d7a0b60be245ac45f08c2110c7ad489b91ae236c014487585e6158417b483185ea15745a24619848209240388dda823b18641c18831011a2b9c08e887506ea032412688b513520adc81286bd0b8209cc3ad87590e563f0c26f889b071a0d32812c24d01920dd408284f31aea0364593889a90eb2b9c43a411d823a2b9e30c86d3011a294c30c83831062389c35b85c115ce285a811d02313513fce06c8be495cf0dd4064824d15ce2d7e5af82729f1b07b41934a1f829e287a589c0ad0b4a091a30cd0af0c3107e60fc81f71f1922d61ba87230eaa064445a826c93530dd417a82f7038a04ec4d44adb8192093413649a9a166064245ac13b21091866418808d0c322b6c5228a050d3a0ddc6dd80c9049a1c8c394875904da071417c814f0292226c17a834f116622d4082902491370adc160877107222a7a30cc08d213a3fcc1bd8831034e25cc1ca90c506ea0934589889b0582186455b87bb13513fce7f98a68913703241ba808d0e461d5444d9086962703241ba808d05ea0bdc0e290b3113520c64188b2e823b04745224875811a047450248339b163612418c1a72182431443a8b13106220cc8634b138da60e6c126866301c22c4c3918ae696270e543ae8b13053d2b9e5738af690eb21c443a90c78da6390c70d50538e4a414a862c08d142d430e1608b509ec7191c73147bb86ee1a741ca80e1049a03246dd87230e523d8c3ac87bb15691ba6374808ea183191c8608e6316094306323808d1baf28ac6eb8d850fd21cac8294e639cc636ea85fc39b0dae0eea85cc1ed047d42ce5af826c982707bc60950b184563292354c72d0d5125ce4b989aaa0b30e5c82c509d87364162130c0bd08860982317c5590aa618ba83dc0c91455416636b909684e30324394875904e1227e2bb889e9c87180c7215025a04a06ca7d4ce55001e392a7b3cfa919123d9c5d24fa99f52089c1168c7a82ef05dc7c750378fb203742bf89b2a057041c5ce408d811a2cba814cbab195a087c6494fa9972608845cb4f4387ce3cc402682829e7f05644c14b538b262d4a78bc6d3077507261c081db03913b6e64f829719b102361cd808d0da60e041dd4e958d961b243018eaa9c8718247e44db7870219842ee86b6982f15f42d44421898601c4210408d811a0e6c1d38dc4982304ec5e8c3791b19292e1fb84608e9f3e24801853c813f1d3c375408d811a292c04f4737830e092204fc09f0e6e2f4404f8255180f183475185871f152f4604f8ba78c1a36ba5aac45909852d061bc902a8e3f0b0419247019c520d8a376c37909fe1c02354c7eb0d5108a606a8282813f42bc082809f16aa1bb4114820903660e04160818b1f0e2d3c0e890af116622d438f817304922d041944229813e04140d990af013e2d5437681d10e3e08a2376c105180e1bb40d98ba7058208542c38db68ddb29144e7821304223ea42be807b0dda03840d1898c96ab)))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c2de8a789dbf0cf41998a9e864f0b241934ea985720b8a74dc201073a36ba71ec2cb06c5375e010801301a936d65308a8a9b5702b421c4da587ea10f259bc50509062c9e79384be8caf28346d5865694c3283457b4a4583a6028412449a5837a06fc12047ad88a2068a393c1450e4d1db602080d48ebf0cf41d742738cea1eb206bc273020a06cc3af80d7011a1db454589831d46056433889a513f30cf41d949a58ef61dac3d68aac8edb09cc563426984d21dc23afc273020a06cc82380d68eb705cc2a143878b82191c35e4273870e1b4c06b838706fe404206bca1701ae041413981b28eb30e848484273811a2a2c1398a528c97192c329851e84e7035c1c386d307361b2c2f589a504e61be61ca899881af285c06b838705a31b3c3d84273849a1be479d40d7834e023406b89c1152a02345188a7901920dd416882730b7b0cdc5374273871a0dd40b9854301be09cc7e184df07621dec3be875d0b790b46126838d020a2f7458b877b0efa1d743ab8dd704da150c0e28173030a428411f40d7834e0b44522833d019204145ee80d70ebe3ca206bc0c9067a0dd41d8877b0efa1dac39286f903220d2c09d83a717ba035c2a18e2502b205cc5308f931471035e08281a101ae01040c446f981921c944fc84df1f850b4612680c906ea069c08282d1071a0e444e78ad9153e1db40b9854301be09cc0c8813b05b609b43ad86f91ff6043a139c24d01920dd439187290eba1c543ac8111021e09b413986130102071485c829c8edb2f743afc1730a86035c020804903110b4612680c906ea0e9c082875f0eda1ca439287590efa09b41d882db139e2cdc1688ff88edb03241ba8fc30322137c6d242d1849a1c8c168875d1bae2c9a3afc24d06ea0e9c5a58bdd13f21d7c3b6877d0762273c6eb85431c4a05640b98ad51b6a19d454f4dd781be035c14c804b008242e26dac3ab1b0e2a7a6d2c2db05a63bbc1364b3798662cdc1684ba7820a4092168c36f05a127e61ba87250eae1d440c8896985aa09b21c3cb05070e02344fc86511bad0e1e1c3896915b704147384969811a25a484e8ba714f125a66dd872d0fd62b6a1c3cb05034e0e1c4b445bd849a0e3414c875103da0adc1cf4387811a0e1c27f8da514f227e46dd87251aea1df451883b307463a6c19b85ff0b7a29ba6d2cda5067a2e9a6d2cda5140a1f4482145bda09a16f26d2cdbb0e4a1df41d98ba6983b0de48644b25858e2c924b4c1a7062e13fc5d3833d0f4a362c1d98ea8854b0a944b442d18e461ca43b8875905a12b6e6d1831685a30d2c168826c90e719c47ba46f1827a050437844e99b4a1f7a270c09f13ad0d362ae834c8693082c155409f813e2c12109c55703d1027e1a4808d15b613841dc8213013e0e5c0468a8b10e60de427f825509d21a9c6d483630fd20b2439587070182369c141855d03d2005c39b82ad1c8a3a8a439c4ff0b82369c060887295cf18347904755830e04e2335c13b02b23fea2d9cbeb0cd6324a270cdcf04250d3602281e88693084c150c6d71b9d0a7615083490539084e0d3821284e316a42a984aa842716cc04f8397011a084c60e8a9714d228ac4d5837104e2093407083950eaa1d645738d79056e067c270834c983b023456dc317067e194466d8f411902071c6eb42138b66027c1cb808d020a0df41098a9714d22c544d580e1067e164c6058cd5113e16a42ab8551050a0d746e38e0d0649084e1be85b3042627fa55ac5530b5214b43344213811a0cfc55a80c10ca2336c5cc8212956b13fc439c7070e5a1fac3d247bb8aae0a1a2d9d059013d09c60e38ada84270414144828704ae3c3c0078045020640aa04fc09f13ad07d67eb87ac823b1554255409f823a07d408281b3013e0d4c1a790ae83eb047404f83b91b9d027e582811d011a09c41c3810503660d941318aad042613fc34e808d21660ae48508c9f036e07d40f78873148a3ca41d5877b0efa1dc439287e11b1a1c1c353813d0282030c2d9809e842702341098a6e84e30474046837d04e22a5c55b83311c7909c608e837d07720d3c66f808d212e069c1388331146227e43dd897c823b275c08e8b04941b0dc427e81450325047608e8aac8fa31f846d1411d8fa204140d9811d156a02348598105036613fc1bc8a0d1d521a8c829877c941b307415c83790d3a28341258ba7071636d43514ba7974e2812700c9831bba3d8a60ec379011a29e44fc8e010d4508461bc84ff0e4a1f8410847d1823a02341cc8c1d152e2adc19887d11c7b2a5c515907b038e431260ec11d13fe304c3288e631bad304e1cc87d184aa1f42603c3931c792e9e3288e628fa3301c5d342118e0e1f44353411d960a047410849ff811a2a2a108c69d011a42cc1088a6f14722a7c1b984ff1e520ebc6ba877b0efa27fc39287e11b1a1c1c6c286a714cf0b6406085c10ee2092c1444211811a42cc0828a5303de419464f80df1dbe084481583f38032003c06a4213811a42cc53c8a311e520db41d781ef0efa419464f872501be3b7c8118706823b047460e81a71355047655681a7023a084c1db86d707e6299c0f78c9f1f5e3db43664a6794ce19442c98cdb19aa154c45043f3811a28c44be80e11825084e0468339067e29ba08ec9d7011a0fcc8598213020a0472109c3f3020a06cc1098ab584aa0e8c85743f3a022) (ReplayFast.packedGroup 6 0x5d425b8b60a08314f433381bd05f112de25b8f2685530e9c1548eb71dce3c6c2f38631113e16b4342853b058a18fc7158029144a402e0a48138967717f475b83a7031640b4702850f16760e046d4900b07ea19f433b8d672081402e1d3818b070236a42fe8eb70d9e141c7028ee71e3627e41c086cf0bfa3adc78d83a703424314342889f20160f9c21b50c5858a42bc0c38f6293f311544fc4b3b8bfa2cec1fa90b9a17a13ac859c175097d2cee81685fd1d6e062c28786cf0a0e3b9c78d85e70c621664342863f1e4e3adc77386cf1e36179c31885990d0a18e40d090af030e2cea857c4390312053c1f3502d8dae40b4153507d80ea01dc38f502d820217f41d086cd0cfe0b048548e05034240b438f81bf215e1fb46b38eab0b42076431882491cfe41f2857c3a1020217f4366867f058240b4056902b8b4a40ac12450919046412441b507b89ee267283cc4f72125246e26c891aa0ef120c7838449097d41ae7b389d09fdb1b3478f8feca0cb11a45725001a0020d8a821c3a51d46410c158494789aa13644a34959899e13544ac50638a16144a82cc4d5129d415629685210ccd2e260de81c31711414e273845aa09b0d041d949a389aa268a824c36d200e424a821c35d1ec52e2629d8529171140de385836d0e2d40ae798843ea04b1dec6bc8f8d0a16067a6bfc50b1afd402e051900aa0470e2c187500b9eae115421e497f9e2a067a4b2c965067225fa7ebc50b03353f561a089ac9f3b136426a8aba9eaf11d485e8fed08b526c61c88f56935b26b426b89b089eb13dc27a8afa9f270e3c0cf8d7920ed262e267898a9f1b13544ca4f7589d6118a7b1c2f70c723d8a7b9c1a120620b0c7b44f6390ea4152737ce6f0765274626784d913a13d16231845f08ea3a7a719c5390a5e1a12186c3950619385e2828e170d6a1aec710834f0c121b2a5b9c5051c421ae24d5c3790e4a1f843838b73018226aa393c6550e4d364e0d68d92861b35e43b5877103320a441864d93813e254a5c7cf9d06c52c3e2b0866895232a445878a969523194454840399e8200e429e41f58c2e340a0f2c31d03c9035e1c581f4813f041404f81b301ae086c3ec80dd074e364c5c74c3f8082392a5c7ccad19be086c10e822519261b1c6864b1586fa42d2363c5570d8d027e1cd89ff013d006e010801b02052b666cc8e32807300e40128102952b0b341b14a2b838e32023f3c241047e02b42d3431785ba0b6c61f409f813e041406b8b8f01b22f741a08ac6813f0e6c04f837f077507960998d8c813f3d1404680d7013e2c5451581e5152d027e50b809f011a035c18b87e719be2a5456c4f458436035a715c1d7014208fa6c6c641059936261c98f72813f035c10d809e983b0b6c6494b2582da2c923f3c1c70fcd12862508e828b67403c0ce41e5838e07942d985cd20f52a463278a90852f0a5c6564a95867a2a52172c36705c92cbe3bd8f5a94cf0db43534a61891213c24fcc5851c651d86126836f0ea11866290855d0c310b5e597845e84df1d5c3a882d704dd1cd639887350ea21d8415b8f8d05310b4e582900b1605035e169810501ae06ca149c2b907161a8c7ea830e81af035c8028292935335ec35145ed870a0d8a149c08d05262a2a1a5c081030a418c089429385a6035c1498385158e2c14188c7d10efa27e20fac32f03e90a760ea824085270b4c08281b3183a035c0468a8b14a6299c1b5838d13520ec43bd877d0ed61c94530833d053a428455682b9062217b45a58d8905250a7619e836b071a0ec43be872511b629843b3877b0eba0e9c08281730a860a7406f834b1c5526a653384e10a0a29841b589a894cf294c1c6836b07622c1434e877d0fc21c943bd87071b1a36145338b728e4f0dc43934eaf8abe3aba393c72714193d06011801d02053cbe1d08b490c061b32715c3a7031636a476f81730a8614142708e2b0d7917b633886751cd22bf2188c15902ea17b41884edf8baa17747554e2b8c8e1aac32f82e305ca071409d8e2a853b150c06f829c9c571afc75582590b7e0a2c05e876d031113861d3818b1b52138435d49a9871a41221a5c34b056e26a414c4c1d85a62b1a14eceb7053a0caa169c2d3202a035c16989d7011a2a2c715839b06fa095458286511b461fa43958aad0e0e03043e18333183938ae3068e9a85a70e6c06b82d31b5b1b4c4ffc37d077513862ea903685a7138406b82d313fd30761b98dad05121da42e087e51c5527fe4ff8b04961f195458749ff93fe0de434e81a706fa30744bc8a390ca2368c15c839306661f7c3f287e90ee21da4395824b1dbd30761bc869d07360df47a0870701821f0c3288da30fbe1f943b48aad07220ae41998771049636b24d5c5c1050d1be61c88f4485a7023454580d7034e26ac58283710d3a30743988f410e0e363416f82d31b0a1f7c797824b0ee21be45294f2f86fa0e6c0608ef10dae0a2414181d51332177c2da86cd0d023d8c5294b498a7a3aac30486cc9357069c06b837d073604145a4835d1eea29a44d580e11e5e41ac1924f7586ba2d445298da30fbe35e44cc8f63a0a22bf25a4c0d716922c1214ec1ed0bd60a725a4c39b06fa02345a4836305923d0438380c1050607543348f518ca2336a7a0c72d0fd6368a79dc6811cd13c86108877c9ddf190c24582cc9dbf1c1c7a882e28b7b)) (q (ReplayFast.packedGroup 6 0x142457745118a222b9455c8b3b946641224e8c4e709d6129a27ac4f5026126ee0a984a68f7b0e0417b474185f20bdc1c081e6826b0e0409a463f87023c0227ac5fd01fa04044b28e051d6e0e9c0d08153091e028c7b9871f0a7614c47ab84551375123e0a990c885531974254413185521b3c09884f5091e17f423e845f088a118470280a7024e0bac0df807f0f7a16341d28fbd06a6410a247c5fd055211f427a813108be111422184ef09d6118470286cf0c7e01cc4e8863101361d041c080730d9e06140c3848f17121b34014835702711d062f385290aba15643a049d180e615ec2d685290aae154c3a0d02505f118fe09884f50bfa0aa423e846108be111422184ef1c0a1b3c093863f0c621d04685848f8bb21b3c3608585091d1d062fe86310bce036c2ac90848c7f189c2bd85ad0aae154c3a044f5855211f40548131024e03042fe863f0d9a0e2423083f50d9e13d436b900b06d620c66b883b08c7f1b0415480a908fa04c436781270bfa11841fa83f91496117c222844309de381441886850a7618e431f87bd05f120c641881810f7a06fc38f4831858219e47b190410702167c7f180da8f7b0124809458da0d23732175ce2b1efe036a098c2a9023617f417586cd07420e244e882a9026203c406f847d1c0a1b3c36b850f0f7a116c27584bd0b191ef61ad80ef01e6141c23e8f271b9a1ef431382468f7b0d641a786312006166c2d087e309122e2429e42eb8d822744154813101d603bc28786cf0a0e17f423e8e050dae0bac2e086270002162c6b3883102360922175c11b08fa17f431885a10b3603bc079850f0a0e381417587bd1676359c79b86770a7a06f411f4f3781e2037c7ce8f8d071e163259dc11916750bae2d08dc30b3617f470282c120d219e45a7845b1ace410427782611d560bac532c1bf047d2746154847d026202ac81549659ede3bac1d086cc906306f42ae89590bcd162e834858a8c7f14ec02580db00520e0413b8e3c8b173c9c2c284b71fe104c6154847d0bfa2594318863f1bf6170400080eb01de03cc70286cf0232046c0988d671062179c1c081351ede162a418c5290aba15643dc802902920be22c5c5fd055211f436780ef01d6259431f8119023604c422d84eb1ace18c42e080011c0a179c1c088310a5a14c42c586670d82256480d828292b30e0413c81db200120c62e080010d9e123c36084bd12b1123e1c086cd1b52370c7c48f1f04f2406a09ac3a11b523cda098c50f0bfa18c46fd85c10002141c7028f2716761b341ab834f06b204c4201848b026a14a42ae89d0826b20c40de85370506179a098c52d07fe123c0988135031120c620184891f12199c418463f85522594287847d01e61b3c283811b087a17f431885c100021b3c22a8ed907ea3c9c31f86cd069e0d6421f855b07ce3d0c00985e70a66123a4b2c2a90bfa11f4367862712ca2992812c04320251d06842874101b529966fe80eb01de381408c811b14ca14a42ab87b9005205247ca4a658b5a14b444f866706ae0d3c1ac8289168927463dc802892cb0aa42fe847d0b32167c4e88a6492c725941a0833712c5299607980ef01e2046c22d84eb1ace0854702843907ce005429e832714ca19dc72f4a6588720f9c009817f215d0c9e1d08679064d27461fa8455055203cc0778599042a03c406f850f0d9e141c2fe86d7023200dc793863f0d9a0e242c6d00b06d6163231fc5fd0d8218fc7ab848f02da1c7a3dcc14f00a9163681283b085531b5c36782a90c5a1ee423a858d054d26b67f380368b1b143c28385fd03160e9c75b8ff90a863a7c0ba817308c63c6c2228dc305f206f42c68a1f0bfa3adc2a18175030a37744accb9713a11ee6154844b0a1e1b3c28384f50c5a18ac23a84650dae17f40d981a11be23adc0808d9909e226b44d290c50312028481882c309163d8c1b283532006434c17c86471f3a25641a587130e2a1f843c087b90d4a0ec4289838d0a122992869c3650dae143c4d281b31d6e1b3c27a81d91d563e744ac834b0e2a1e043dc83b10a260e341c58509146d26b628781b301ee06844d68fd58eda3a0c0c449ad8a1e06cc75b85071b320e9c4d68381051236a41ae90c51ec526b628781b31d6e040407e8eeb09ea434c7ce905901be26b40408e6f0f8a3f524d6c0df1ece1f144d650d38a1e141c6cc81bd218a433486450d180e60114057472f8e5e0672867cf3105f10aa62fe82a90a1e1b3c28386d70366117c22284ef08c20e9c75b85430b0a06140b984bb0d0a14ec31c858d210a042c4ac50cd808a173a76ac2c11da9432e78d8dc2a19306840c450c5829e0524818509b9282255c491838d209141a62fe90a90742100c33f86cca05b07742a98740994b0dac0ca4b97a05a327c652822f172d40b68168ba5044a2e72816c22704463352805c4cf09aa2b32154c6d705520a9a59dc0790b0a00dc25b840293f305240a780fe8553143c36785070bfa38140c583a71d6e0aa41c08da913f219f433b84b71f12359c318853d0aae154c7268287050a012484d49f9874e062c15483811b522cec81680fd01ee17f475b850f0d9e141c7028ee71e3627e422d84eb074e062c1c08da91d6e068483486311cfe419c01482c3201541a678d889f0d0a41a42d642a9967640b408085fd1d6e03f407b818b0a1e1b3c2838e050552) (ReplayFast.packedGroup 6 0x119c4a2421580e208527cdc37f0d6d360e2808d829d4b3f6475285de9e3b0b0478e4949858a1cdc4a44f7786da17347bb8f5a9f170d9c3af4d5b86e2064a43cc36b10f1306e07c8d5a8c0f181c60d4f7386c200042e0835505113dbe0188c869dcb3f4c772474b982e1d2a7b0c3811ec13d5e1b78f9a8f2313dc3c84ebb86d63aea71ec18d1c793d0e1bb86a49e130dd40ca487986ea21e2775c1db05e53b4600c800f01b5134e26684d311d53aee7598194871305241c445118af21442707c55f07cd30e63f684609677038483a4a6580fa100a397c72f0a25292e1c78f5a84bf097c2df474f8a7a09643a74a078a42100a4e8c4eb09ce12a24ddc36b133f0ec4768877c8c9b06f4326498b87020a1482f828892b33d5417c491b86ba0b047c5487986f2281a0a6c01305860534480413181aa076c09847f589f21f12326c1c105090e2624583888b1b0e347ad458b82f61c7a288cfef098913d623482ef89aa2b72175c59b1bb5079e2aa83e4826b133c26a899e82630a1402490aa81df0e0c7e486bc815704c40f380ab05de029c2fe847d08be111422184610812049c09a80ef05d60d2c27a41358bfa11f422f844308c2102436785a50c6210fc59d8f8302690bbe17786d70156143c84042ef8bfa02ac0f3813105de11d431681530696091c12481d71be613d44e8846289eb054c2fe840900fe1fb42c6848307120e94844442586d63f92178c21909790bbe2fe80ab02621b5c287845f08c213ac27381b3074e3adc7fc84f50a85046e064885681df0d2c0eb8a1f0492199432e842481570bbc07580ef01e6046c367813103ce02ac23e85fd1c0a054c288845b1ace13ac27382f10952129c12486650cba166c2c545118696054c2c68e2b048e00a43f18487071102ae2fe847d1c0a02ac2d2843f087a18c41ec813512ca00a47ee824702da373209ac5c10002074409a8dcd1fc10d2e0de8a6485df079c177862d069602d406a876d03ae09221a5c6cf05de113c316862b08ea11940f381310dae17f47fa834a810b142c042434b89f2037c28781b303423adc080906102a63f747ae89a5014240c41e288af1c6612ac1b2864703da0dac28781b30a220d2c48d87f51f62205a288c7130e2a1f843c0909307620e3443c42ef85de17f40f381310d9e1b5c288458b87c6005429e45119c0a143c0d981a10202054c7ee80a11ee606f40e181bf0a520be41cf83e30c8e06fc0de84d90a210bbe0f381310dae143c0d981a1015a3f720f3c5fd05de11f40f3845f09ce13ac230813112b2162c31881530c9a129c75d81268b1715ec2c585ac92b31b3c09882ef03ce17f423e845f088a110c27384eb08c2381452583f9131618c47ec85e712b217f423e845f09de118427584e707ea262c31884431fb2179c7028135070202a40a9812704f63fdc7f6498b812626ea1b2c2c104c30e8419241e78d9e17f4177847d06ca116c09881e709d6139c6b382610c623f642f382f107020464141815321550d9609882ef03ce098408d836492cb14a429b85e68b33157479e438985863c221b2c15303123a7c685426183ce17f4177847d01d603bc702813104c2116c27584e70b1616b444f8357069e0bc40a982f284c315ec04985ad0a52199425581551871079e177847d03ce0984054843c84c3166409885fd05de11f40f3845b0b16189c36784f909de139c2758d6701e6259407880df1c0a1b5c08c81530952191c32e853d037a070c14383892152397c25f86c102b209841b2898b0a16066c3988d790fc21dec352884b209a22da4c5c1bd050e258c4b9881a8713262c34286cd071213e4848850b1e86067a4c5c1c307420c940ac84f91eae3dbc4c541e785de046c0f34959837a256432e8f8883cf0fdc22a82ef01d603bc2fe847d1c0a04c4775843f07ae0f647f885c1000212747eb81191c1e079c17c4e0f8702427c4acc5c1000206f44ac8f8906ae1b047074ff18bfa11f43184fd7893e126c7934eeb82620bbc36786d701260fd407980f101be054c0c4815902a612ac3238f571dd53dbe848838d10393d5e7eb8f439af21dec7828f37899e2b12782c36b1df70e3c1d84eeb89f2262c1b58eeb0efa0ec41c684cf12ed3bae3f0909313390bbe36b850f05de06ca700cddd055d0bc66f982f08c9b19342544dbf8cca0bd26b8c3571c1d259603b896499472cf4178c4a705e2129261cc14d00512cee21f83d70bcd162e27384eb0cca1554252448f8022003c08142ef826217f41d38eb705de11d43168e01091e3fe47ff85431dd6061474f8e2508c613ac27384a71be641aa247c5fd1d6e0bbc70080fd1dd6113c23a8131091e173c77d81550956191c1d386cf0dae068438f8f5d09b22cea177c5fd1d6e0e9c09882ef08be11847fc854309d6139c27ac585097605cc254865d0d090bbe2fe8e05074e04c427a8d710b9e011c2c582ef08b5162e09884f51ae243342e7815505f219743328647008e00542fe86d701fa04044b28e051d6e062c367858520d2162c29e84f319460d4c61c4ca385f2191c36786d70bfa0bcc1ae8c39a006144461c8ce3082e36fa61cc469213514462888c8719a6338c61c8ca3043a3c12177c4e709d6062c25384a502aa05341778da9206135c62478130967714446b88b3b1e03133c55e4b3b86d62cea6b8c4f715c92cee5198b3b1c3e))) (q (q (ReplayFast.packedGroup 6 0x6b400f402587361b3200fc5350a5e149c29c81a70812205c1a284510732393c06f801f1d3627fc75181a70992009c71986d3004a13e441c808502b23f6a00fc34504aa0e645bd837d0a5e149c00f85a9042e0eec75186d31c8a20a45a98508902f069c40b48c18736350a40bc52f0a6a14e42938451068a0274204c03908a2102214bcc19052e3452347c4c909f2009a116d0a3043e08b466643c99b2a1a3c10e90b0868b0d142288864868b06b41e484650992009c0d388390a1613e40788345102d226e07982ae90cb1b4c70d484d84d633ea1e4c3c708a20f2422d46958dba4042347cc9f04423352228cb7b08a11a1e34786871ac61a2c69b46878d0e1a5469f468f9a7a35943478d60905303c4482450981e22132228c4c910ca20a43708509002e226c22884771181226e44d88c6918306cc1d3875b0fb2389471948658992009c414850908a221940d98c11074e1414712888989aa23aa432c509002e11dc460482990ca1b4c6a984c9004e13e428484650992009c41488cd0f6e22ec71387250276356c4444d53899213540134d4386fe3c5a284c01711820f161e383c50a1134966cf819e8a1310e42978527078e0f14284843693530cbc1b389a9180d32fe27c8cbe804b11940124cbf86d6387a012c3c7003e0f240128e3508b532ee7d88fd298eb0e947dd4b7b90ca1b3c7d983c7003e0f240128b7a90cb03c44724817902e3f144324c4d8156425a2b5c3c7079615aa625c337076515ae0bd856a96f717f42318b7b0f62040a608c18b1b312dee23e8b7a981f303c192483981e220e25bdc3c7079241ba5b8cd8b1fc923f61bd8f7c91eb0e0c17b48f38bfa18ca476c2b9066619d46c448db86da3dea45dc3c5079622a628284a690db05646b5474991761d2426a88f28e930f1c26788fd1eba05d40bd8159107222a41b58d6b1af63ffa264c4c9036222ba264c4c9078a21b43a485a50a4e14e446d85030a02145c33380f1109a23cc1a08fee91b721b4264847f10da1d2470286210a3521b6264847310d9234e28186d10a3521b63a4852f0a4e0f1c1e285a71b5616a23a4c3c7078a1324269c473086d132600b88c0813b0e646d740178992103404e886d0992103c04e83c519ca005c316840516e22cc2264c09d078e0f14670409d880e105446d8017013a105c20384d3080a14bc1e383c5079606140c38cef0c5a3c9425584bf0991005e2698405003e005c5bd88d309a223d426983c7078a02743a48d45030a061c626849509b223b23a4c21b078e0f14203840f1a9e06140c3823b18ea312c3a48cba91eb0f1c1e28d2491db0f1c4768f5d11e92dee1e383c51aa52dd6281851a96e3049426948d3824a02ba269c3c5078e134c47c84050a5e149c2d383c5078e134c46988f90c5a3fe247cc411084610646a14811880e103c5dc41cf807e073a269c3c71fc22042264c4d311ea13244764811878a2e7a397c417177d066e28583930e5d03c6078889b013b20441e383c50336027428c840716f5066e1e383c9078a0f2c0cd8d530a2a13c2408c3c707920f141e5881108ca354c28b809d09e1236e1e38cec91a7234c1e383c511b62ed42068bb691b710542038bbc91a71064855489b804e1364078488f837206ec3a8480d81c2308224cc395205503c640690ad119a32fc01380f109fe20a440683c50f6e126474388cc90db0f14671480d81e22044406886d09fe1a841e2850710523a1c3db4829878e0f2c28984cf0a1620a4469486d90da04ec7c28bd1119a1cb43f58d850c8e422a436c3c50796135425388cc9023204428c851516e920461e28d4d16e2066a406c8c1078e0f144068477215d203627f86a10a4e14e41e2881110da023432b87a50cd223b43f484ab0e563042078c0f11181009e013801f002e009444d4509815a16a2078c0f10a121df4406486d90220234447480d88ca0f1c1e488db036222bc6f3845b0c1a21b2284c3c50e4a1f847438bd11b0a125c466419b8a2e3662078c19b08ca0f141e3843901e206147ed40f18a12142c23283c7079220bc22d845d0bfa03c447c846d1019066e0cd84cf11a523ae26788ea8337066c26a88cc83370f14743873108ca0f1c1e483cb097e11740ac80df03360f1c1e58829a16620a2743c7250fc23a1c5e850af815210e2837c5fd08b5126639287e117a212646c24cbf878a0f2c2808cbf20de129a65fc3c5079632fa856c493092a41b25bac3c516ea3662855c3c7078a107c2088d409fc701047f145b98b6a16e4158509f8cc63c7284dc3770b9a13dc35350918ab21aac72b5089894e3dc425450838b0a1eca48ac08d12291c5e1bc87171e5541d62148df2a0d729ac54c833314e141a62bd8246a0bf10a41f1504d80e2011411b80aea087157c6c1504192aa17344ab430d871e0d9c15c83ab061a1dea815c46d01c2409270fc38f0a16387a3c8c3770b9a1e42812c50b09ee152a809c77d0e4a1f843ea8d849fff0cdc35141cf8a9e073a7fccff91ffe2f02800c0511feb011c0c44d539fea354c20a8d449fff10646a24ff9880e10445dd4ff587d210347fa4ff7843a32b2692cd25080e347a7facd4d080e354a791c03f1e453fc61b690829fdf42b469e4fed8e4a2f4265fc501094932ee65f840719753f862038ba09faf13ac27384a49fa725542348ae2839f073c1ea4fb188da) (ReplayFast.packedGroup 6 0x4122132c3a71b5109861a58885030a0c2c130880304ca215a184c47911a509961b48185030e06fc0de8845076a0e2c19b8c5d162e2d2c6408c9f17ba0c243bd82650ee10ed60e181bd01922f7419e869710f62fa47318beb05e61abc452430b869606140df85310a5206f43f388850102087c42a830b076a208e1d281bf038237fa1dac8970ff6208c0d485431166037c064837509f20ed2411c8670ff606fc00e80231046040c0708bfe861706fc0e181bd0742303a183ccdd060e315c62e430786160c1c64f4cdd99ba0c1c6354d91837e06f46498ff719bd363e64886911901087e1cd821e903f194440f4ba98ca2221a5c4c1c3037a2e0e179894b82a62e22478c1c3037a224e83882f4843f07040e1821f06fe224a10fc857043e23c40e0801d03860d8c422803691e30ee410f894b108a23c25acc8a50b9a228a478cbeb037a09ac6494845802a008c08f80d2843f252c478837b06962d6410f81b11089087e1bd834b16b20054011821e96b314a429d8669037e06f441d86a916e5087e5ac821f035a034a5acc1bf037a09ac5ac421f837e06f45ec8b83043e2f5a422c1bf0382212c42281ad09fe17343f88fc310921c8c6bc81a71032142c59d8dff107923c60e081c311270d8c0d6891a9117222c449865511e1222e328864f11152dce6478ca9043e2ea25accb93131732041118c7a92cb32045ce821f193d252e0008da912ca0ee4689491b802a007401180d3006d240e448865112052236446865111fd23161be8229802a07040de802304512216053834a8fdf0cbc1d9479d83521fba3a5c44d09851bce280851a86630cc419d889684c306fc0e182608dbf221432888c48d53214432888628ba31a0475145b9869e0c92295c0c910750f462e886cb069e0d6435d84e70b7d001e4188006855719f436242178142074c11f41c98bfe1b32098c6631e150216820891c802f005c7b9839920e609541bd835f210e18343a54017873209541bd8da91b1e085c00b85b907320dec1dd80ab07320dec1dd8131042e0a0417c86ab04aa3c7c2ac8d8f0b720aac1e890730e96072433386470b8236442ef852b0b6e246c5ad8f25020213e406f80c11d463f747738159217a119404286a913390f4614082f90ab21aac2da861f0bbd0aae15883d1055516e610b813107320dec1dd85b90dbe0a0484c46df8732085c6c88d8f04aa35dc3ce804b035a1b7a2dcc2170732363c1bd8da904aa16e400bcd7703ba012c00b46df9c960fcc79645b98262085c14082f90ab2191c2e086df01820e642ef85b902321bcc0d8808c8de706c435489608dbf085c060839904aa0dec78f8da920e60eec36e86df16b217d40468e4f0e960464842898b12c2191c2e086a8842f36441cc8d8f04aa0dec6cd828303b6085c5b980f91e590b9e046894a842f0dec12a828307323c342ae8f1f1b521cdc7278077013904c612a837b073204c43798f7306c504c61cc8255042e35dc1bd82e706c607440c7864d039604c418a8123055612b477042178b8200046c8839904aa385429083150556385c10b81ad07e52ed64088bb49c2f38542a8818716b538561cc85c10002363c1bd8da90092005a6c3c165066619d41c98d869c0b054c6c14c37871e411459d4c29985212cc61b4de58aa6370a6f0c60d1c9d375629386c89b5719f433b85089b3f139428d4d998a162cea5afc0c916be3f126cbc36d201136561fa84be9b1704ec7f64d7b88e6146a6b2c7250fc22f446cb86a49aa711cc46947858da20e0c35c427f8a061b2429386ca83ff18243018508806300c410f805d0f0a07fa13cc27904fe0d8a655c5790c821422183c307060632aa62bcc6b060a315a6a1c0a3013200a269fcda11cbd34f67af8fc28a4f15fc35d85b50a4d30462da85810a110ed608783b503292e1e1b68efa900f2f44403870696f7110c301845e92933b543424017802e252231fc0170c7d1d3e00b874e81df005c0774b73802e41725a9c017218927e600b89f89693005c5b94a29802e385a512c0171dbd27fe00b8a24920b005c5a448eb802e3cba472c01714511cde00b8736919b005c72148b5802e22d22f9c0170be5231e00b8b869177005c86348af802e3a5207fc01701fd226600b90309113005c80c4839802e4072418c0171d5520be00b8fe88e97005c3a543d1802e0f42416c0171f1117d600b85f49053005c6f04817802e37523e9c0171f951d2600b8fc88d1f005c7c0456b802e3daa2a6c0171dc914f600b87d28a73005c7234535802e38fa297c0171c41149e00b8e148a13005c29e4029802e00a2264c04720bd11462a68f028813011c1f043cb830213021e3c7610ef90f161c7836b09f220c21a4c01705120a1405a8de48397005c1ce825505823644839818f1ee6421c014907d069103c61ff8eb4804f0d741a982f2803f005c0e58036802f13240138509078e0f2c00b84cf09aa20bc41684bf1072060445d40178992009c00b88890a1610241c78451078e13e4078801f027635b439187251af21edc0cf851301be149a00fc4c9004e007c45d8748802f1324013850b16f610241e383cb0ad612fc0ac8d6b1af21dec3da8017078a11943478512802f005c2048c4b1131149e23284608a1303c44728509031614146cc4509878e0f2c85981a91112009a204c01f115d0d161d086ca803f)) (q (ReplayFast.packedGroup 6 0x54284401d80520056130821f068200540df8261037a0f2410d85310a52259405485ac802b06fc13081bd0792086c00a801d0a7606ac08d8023218200e44b28c81193e336c77b8ef5015e19a466784050aea124c20987891c5e3a4462e81830956222a01cc21f06820982011c1ab023600e410f83a904c206fc00a81c3037a008c1c0858b01a620fc0d980c9073e218c4298335102506ae10f83a9037e070c0d588150382162c3ce81b307161fe20e0c1ab102a087c0df8261037a0f2429d87f721820cec7a841ab80721b7c10f8261002a06f401186b307060e143fb80d30fe60cec4b94039843e203c08d81ab101e19340de81c1037e09841e486df0a62086c29485a90c4e0a1448d86210ff6087c1d48da910460e841328331007221c47a0852a80730e8429881bf04c206f41e4821b0a5216a4411811b0dbe087c3548038901f06f40e081bf04c20f2436f8531043614a42d48627050a1fec326821f0fee1fcc1a08a2a8ff7193436f821f037e09840de83c9043614c4294853b03860bcc17a813b02a6199c2d4836b02361b6c40e899f101d193610f81bf04c206f41e4821b0a6214a42d680a90682259210fc21f035a22aa10fc0150046087c3fd80d511fd087e10f88c5043e046c45b8819023622dc0df8261037a0f2429d887f2182302c19f864d192d087e13080150046087c42a80d30ff6032441f481d871a0e3c411826510391b7e6c882608cd309840df81bd190a328410e8cd08c9b09840df8ca9043a336a0e6c49700760732130c64d108609840df81bd047e22140c388350cd2046c4a587f68cd3210c13081bf037a08fc0c38835015a193444385290a7619a468b888d09b21b7a326c9a5181e221c4218261037a19341c286e10c4e0a1c442908c934b2694421464d9086098432688430a6214a40df81bd0482189c3f34c0f908609840d688c4929706f466f8c1d1881221e0de81c1108609844438385050606bc84648879086098444388350702252a443c1b1035622dc4218529037e14ec0de8669110e302c647823f19b6061c18b4c0b8ca221fa604c0ab0f6123fe0e081bd1d2e087a452c3830cd921de1ad86ca9097087466648379a6e32dc1108c98845b08b48518c7f044e327229bd005036500e629d85290a6e14c401c81bf102a21dc4258837114a038419a81ef1f26302428586d511fd2126280847f0a351fc632890488f2311b43c846a989ee02ac3f888490efa1f8483c8d3d0d512ffe27b8d9692cb06fc0de896496af07545ab4bd9893a0f7471c4bd79cc6264a5d4cf6d1f5e1b1218fc071008a158477f4319863e0c641b14b89825601843714b8380c202cc70c4b778d5600b25b8c2c71f592d662ab857b085a16b20e6c12b039922ce01984191d4121364268be085270d9c14947cd873a22ca2c3c3910f99020e2c38082902310444084b4b82f63cea482c5a3202d240e2808d7a87a31b3c1e848f7838632aa0e4c3a5039123c62808f4c91cb0e0c84f48398aa6395a137c359107107e61b7826e836f06dc0fc48e18b0e3e7a149c32f052522ce60b88e48e9f17cc3a740d786ce035a457c3a1120918662a886189147154481644e1870a1382448c3a1115d21ee6d586c890bf0dfc1cd885e90cb0b2432248618906365242fc6d31baa2192243c487094d09fe368827e90af0e941b142e5865e0ae4172485186d60e3c2858cbf076204246be422986d605144cf411b823608a41cd8dac8453046c1c28265045121263f883b28237041400a802301a6046a422c0ab011908a61148dc486630cc443f833510f5046e1308843023620fe0df81bd17ae2f6410e8bdc907b0fd469f452b9db6302a114c2291ea60414368908d04c236442958bea8453041441e8385045120f608286d1211a14c429481bf037a09845f585a9079214aa41dc36b1ffa267a41ac1c3037a0e041794833866a0eba40fcb551d6d206e1b5838f20260ec2409c36b07161a8c5a588329007191c1a543b59f56146a0d5c58b0356070c0d488e1076a2d4440147f1867a0cdc43d43b589fe14a429d866906d60ec4824877d11161c941da458b91c206fc0d58b89069e162c0d488030f3b06f427f836b07622d2c82441ab91c206ac36a85310a7639747da909683571e743f881ab10260e3c5bb85cd0352206a409c4ff1eee215a0d5c7f10f3a13fc1b588f710c234f440981ab106a0e3c28689e310661c5c0ac8165120622cc42247f18f3a13fc1b581c1037a1fc44198ebb0e2e03042e0828b07022ea23f8c79d09fe0dac1c783b30efa1f847a4881f0d491e7627f833706820cf43ce87f116b220f4424838d1eed1fc62988529037e06f43f3883f103220ea3cec79d0fe22d6441f8819870223c23f8c1bf10be2144429883b06ca42540ac881b071e14344238f048f3b13fc40c87f10f3a22444518813212a35cc1c788348f3b13fc7bb8b91071e1e723f8c84917221fc240cc1ab16b22064424838f1eed2d662988529037e06f43f34b4b8c8e1df46c582f890570e2c7d28dba903f191c0de81a9105640bc40f4b1786da3a3c35248b3837e070c0de871f069e2e0a44bc4f710cf0db419e8b710f4921165ac88528ff30e7c3fc426583160992410c36b0a1613e41d78ebb0ef61e0c0608d790ef2067c28980df08ca049a401c38f071620821dacbd1069704ec6c1430b89ee) (ReplayFast.packedGroup 6 0x1f7c1d7869720f10d2e23288d2819b000c1bc84ff17a20654095803501990d0e1bf86948007234445a84d900060d0c0ba8f5d07ea22fa1a1c8b509aa232a084c48310fd00561d086810d91000e41388b50a1613e41e183c10212000c34e837909c61d943fb872d0fd21edc6c285130faa005445888d9116a11b40d6880a82d315540ff410982121a74001c00311c5042600183c1078622d427c850b0eca1fa40b481090c8e36144714169916a142c27c83c10786138c39680030276208c6ad81531129042645a84f90a160f041e184e30e72000c255810906860dac1b8837910e222e444a815911fa229c60388fb090606248179075097d04261e083c3116a13e428587650fd2000c08485c11e56238a084c8b509f2142c1e083c309c61cb40ca80c10006238c00a88ad02120e544358db310b236ec0b44109916a13e428587f70f6e144c0848169835a201200ac3c1078622d427c850b09c61bec77d400391a20d2c24185050006002c7ec80090d72196400a86c50556087a00ac5270e6e12f2005c4830a0a1ad435d865f00130d3c1aa874f0b761b2a001c015071e23441a583bd000635e43bd875f1ffe2d2c0044003916a142c27c80030a261194468838f0696120c2828d6b033e056406f8e690d7e19dc340816900161d7a0b4c4830a0a22d427c80091896002e3be8725032604ec254865f0a510026282813110f9000e1c7834b0922234425788b509f2002c00480030f6a1edc3df8d790e4a1bec6b581930ebe3ffc0b48146802b0d2c282801511590ad613782b4877b0dac1b886d30a0a04c4440434b89ea0ef41a5836b11550ef627a838f11550d2e27a88d1116a142c0cb84f906960ef41df88ab075206cc46180a9106a144c232877311be056425d887116de10f42aa86df0d7e359a46fc8b509f20d2c0cb84f511560ea446181b30152237c7fe819291bf22d428584f911a213d445588c3106a144c23287231af2067c06f8f8e8ee713d445588b50a1613e41e183c111be1c8c39287730efa0ebc3488b5c91bf22d427c819302760d2c0cb84f511560ea40d988c30152403c47a48c391be22d426a88c291eb13d445588b51ad635e43bd8efa91bf136445a48ab916a1b4c45548358f6e1c943da8d79106913d627a83bf19ed20d60cb88b506960ea46b58d6d0366056441a44f5916a142c27c88df0fee1edc28983c10786138c37d84f51e0a22b227ac1ad09e923be2af83de91bf23441df8b7d116a136426a83f5118513d646888b511be0fd427a48d191a2133c45a48eb8c8e3c72470c6030e9d237e45a84d51015236684e88ee919b141401486b490470f0c1e08822918f0dac71b48c58912403210fc6cb10ee0d3c10f84f10b6e1aea393c2b906661c9a45dc3850cfa1b7c0d585dd03ba3c4a1e8c5f107a122de22185d51ad122d61a588d889d30ae419984e8915f1b8404f481f903e150a13ac27508bd22ae26a88b0913b100425f48999e4e1312448c5f705551b2636486cd0bfa1b82446c1c90dc1222e1d38e24910f141400a487b83de0c4a416c6d11b9d0d2e0d8834b1159208e5e884ff1d9d0d2e411834b117d200e3f0872517a2200c6c2434b910e0d2c46f847909ae232c28086d50a3520361f188f08e371b542fe8e5d08f2227428d90530b0a3ee22f9c3e107be003c50341698e3605a21a5c19706950d6e1ad835504fd0d2e1a588e30be6208c1de83bf11a61b443e9847b105a3514402844f101917ce1b5887b1116170436885f290f7208c45f846b10f5222e41188bf071e0ec43c086f70b22186a444c3a504fd0d2e41384ff071e0db434e83c307823c14824877b0efa191c32787730e4a232c286819306962342411c823110f06a44134885866e40da43fc3f52165208e6a9882290f706bc402487187860f042718739033921561b68fe4905b373c435482391c620b426e8823071e215443189031195215626e8823071e215446588638c9e412242ac5190a2e1434468848307ea397c42a8f5d0886060442fc6df0952157c7e84855a17a1afc72f48539af2210e3bd8f04907f1a04261410987860f0427187390e5a067c0848194906b04ec418c0a9031120b6411838f06da1a741e183c109fe39ac2714823836222b240ec3a104fd20661bd8e40902f07542d08248902b1974011426584ca068a409cd371796088c666480f84aa0d4416382851b4e012c00e47fba0ca2c123fcc2c111e91fde1e083c30ea51fce03c87e28123087404847d38a0637ec35d86b5069e0e0c2af8e530d911ef62fe847d0bb618ca173c2e715011ece16087bc8f3b11b46dc4121824230fa00ac01510bd1d3e00a887a800f00540034749802a350a39bc015182107fe00a81fe8dbf00546d54527802a149a13fc01504fd072e00a81ca869300541a446b3802a420a354c0150e9d03be00a80ee8d1f005456c4669802a2d4a326c01513f117d600a8b488be70054514458b802a28922b5c01513fd14f600a88ae8a7700544754531802a2382297c0150e6d14ae00a88cc8a53005445a4509802a17ca249c015118d104e00a88ba873f005444840ff802a03fa198c0151131099600a888884c30054418421f802a26ca0e1c0151059070600a85f4837f005440b41bd802a1f4a0d5c0150e91060e00a868e823700542b540d3802a14f201cc0150f6500a600a852e8047))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169a05dc50f0366077c084850f017606ca29bc18b02ea2cda05dc5370176222c07b80fd05a2077c2e784d9127d173e2e780df09f221c40df90c90102044c38987e109b21e9457245cf89b229c229bc0bb0bfa3adc33e86770d5219c444580f701fa037c0ef82d109f242a46ec85d3121e243447f8537037e43242e780470956191c1d9877b0efa1f848498917127a161c494490f889e21fa47fc8ff01be13e428781bf2192020426c833d146639bc3f887fa921b168431848ff89b229ea0efc50f03be06ca3d8c04b1c95077e05d82d10a1e06cc0ef87b10175077e28781b30176143c2fe85070316222c75b84b703be11d485c41df8a1e141c0c5888b017617f475b84b70cfa19dc35485d30bd205d40c5887d16c2077c31682871e66159205dc0bb11fe143c0d981751eba242e06e8459111523fe28786e111f606ca47ec5050886111401481bf095123d635e8ee9100d22de1c28505090619dc33e86bf100e22dc47a48fb870a1414241818b111613c422184571d6e19dc33e880711eb00a435e48e389861afc5b048df81ba0e9c3d640bb8176237c28788e3036617b66ca848909da13ac27280dd11160e9c3d6887d014605a205dc8df07ea02ec2ddc17b107d02ee46f83f50a1e1b841c288e31b2a130c27284eb09da1224245867d0d82363435f84631f0e201c2f686df0d7a02ec2a980390b75238e287903a91bf143c46f817b0d02207c0d948df8a1e120465d84d91f3a29ac66948d9887a234621c855507cd215e12a885691970e3c7c5416987ea42f45918169087914de46585371219232e19d8335125503be403902701dd230e7c386de917f17f423a90528a97142c2a548b997f22f1c0838c248b772d8425f8481091616ea45ac4d5148122c60e88d76915b11b456445d3874e174c2ec86df0e9e187c75b45f18be216fa455c4d5126d229e26a895e912b16fc011489389aa242a440c5210af20f9c21d487f83423d72117c22f102521f6198848b164d09961d1826490e311a455c464589121912435cf75097d21760e880971f8121662448e5e8c3705e430d481d84aa0a0a37bc4d513111ba619c89b08d1b3db47d780248c3705bc00e45bb8e9210ea29bc32f121d01e603c801c8a4f084446080048933069c002434b800a1b4c108415b83a2366c14386ab20350016108800506120844002882d15fe25445628211000a140c4678a51071a0dac368852707620e143bd877d0f021aec6bc87250e2a1bdc2e081a9132e038461b881d03321374555815b194a030c063834b0c35001657e8ac5000a0844847895104220b444cb849914a10e1e60d801c800b001457e41118eae0d9c1c6824d12d21d82002c951000a044456b84f9070e40145138d73071604043ad8ab2870f0f144d3411192a22b141c383c5132e13e41b5846d101e329439487250e2a1df408883b101be0e2c2a1817315550e1e29b800592a216ec57f8ac5000a254427c8a151aea2942002cac512a208440028cbf132d00161c284f9119e29441b5838d133e0ec43be87810efe1c9437b86f5194a030c06384d909aa1a3456f8af510b21414544833d027a0e1c0028e6f01be1d6c2a1885d1555001600286e8870f164c7b283870d3521760ac80d690b314140a990611fd6198c2ee85d5095612a41ec8485066207fc0118f750b0a3ada413c7210019201e2ee85d500451a36338868d1d323ada3dfce450c823ab230dc1130c363d9400285910dd11bb61b881948933142c1b58c3684232c0410881b1042212644a881a9158a3edc4cb86ed071e0c4440344998422126456286d508f21bcc0d487bf09fe41243278af490173f8c725449984222b1424c89508ebf0cdc3eb449983521bb41b687bf07621dec3be8a51119e209c4cb8d790e4a1f8427f8311070203840cc8ca503261c2c352812b0186031c57a8647028e3c7438c8aab02c21b8a108c4990752084224cc1b3158a12644a8880b1bb21d7c1c590471555202e4a888590ddb203c57f880b0dd92166802849995fa084424c81b31812209a24cc21112a212643af838d14c62e444f6475f86da0ec43af877c893306cc74482110dc21264413c311151112661c083a70fb203742bf873906ba12641c6838b146e0e7c3ad866910e912661c0836d06163d644cf430f836e0c3a108c49904222b12293c95101b2203c5f54211a13a2bf44a882110b7625440d385270a16209c4d3452789ee149c28987b706f236e439287e10d4a13543d2885d17a2191c4fb813b11fa27f41c9819b02b605843ea9024842325440d3837d09ee16ec10889970f6e418a428c6ef0ee91d7e392875e906b0e946264827972225c2411cb3b1cfa3f12117c22f1735126624c909d1589203e0648a148dfb142c37e8d9889332bfc4a88ac5034e2bf45288499132d202e2e68a14900f0db41d88a8916821df2402c1dd0045000e0018b888fef000c5c147d58006201a374c0030dd1192e001864a8de3000c37841b7800606da375c0030dd50036001800c8dc7000c371477580061dd228fc0030a3d1b9600186e48ddf000c37746e780061b9a3dfc38f071a25da3b9c3a10ecb1b5484b475f9b76285239ccf1f129116ee2368afe878b21441e2452792e21e444d344f58386203a271c38504fd0f0e1c081d10582224a1e0c77d170d0efe03080e3019b1c9406643bd8ef6) (ReplayFast.packedGroup 6 0x186c6e38c0d1caa12340c78d9b03ca09e2175cb3102110a0601080bb0a1e0bac0d38fa90f8613bc0d38fa9091e0edc1be828100ea371c6068d9b0b061ac4283428187ea365426185e11102091c140823e85d7008405d83b706fa143c0d38fa90f86144440b82eb02f6159448d82471c523034104861e85d702ec287837d076e00840d38fa90f86144436e88450a0e123c17585838c36371c05e890a8a23120408484ef82f60122084c23909de01dc03a891b127a144408444ef847213bc72d85831279187e70381c28acb189c2cd83290511118e0e880271b350bae40b801b108a09ec3d6887f0b36246c714427b898222746c6870080931d643408b54804300845a58048804302ec36b80bb0a1e012413d802085af095c05f42cb9b621f0435e4043808e010c253406f80de01cc7ae427b815a061473484810d7e09ec49582d684f70edc1be832700e60ffc1fa885b04f5055e0c4889d037d00860248b4b004102e625f84c107fe19ec35440218092143c01080b90b4a207205cc483103a397c2d186bf05ae110c36f402182ae118c0ab80bb0596042c01080d50c4202e422f42cb801e074c12482eb047d055e05d850f0902055c085429d8eb21a043a54049809202ec1db837d0a1e0a740bd82cb015a0284598862b1c9a08dc39b42cb859612ee0bd83f5107d0ca61ae8259065219ec01144a18eb21a0442c81fe85972cc436e862d102e21142f4824704121aa424482ca853b012405d83b706fa143c25080ad012e061459888fb0dba18b4312829d0f960904283882910d60ffc22487ad09e1128605d84a104ef0edc1be827702f205bc24681d103a6007c29c836310fe079472f44a180922cc4231c62d0c4a091c6e684631eea3a4c10c84be891b092411f859d1bb50a062d181d10f5909de1fa84c31b2a1afc7ba42399b9a12ea10bc32b065208e47a7402187e6091c010852d1bb5055e1f984ef0a5a00842bc8577004900861db837d148a09245ad8e4901aa09dc0108a94809302ec02486dd076e143c246821702ae0104056876d1c923ccc12b80b9103217a422f84a10c3e18840ea856482af055c31382810491085e24680bb07e6012436e850f042e01040c2876d11f602e414e84a188be212c2448508842f02ec2468049076e1d541f988fb0312085c7bf84a08eab02ec36e837d0a1e05bc1f988450eaa392429c887f10951d5652282171b9a300239bc32b0d061cda246c0bb00920edc1be810b030a061c24690a707fe1cdc11b82870c3e070c33d82748e6f0a7419282c90d51123608580a1012e1f0c47d829d214e0ffc39b86a90c3e189c13a87cb048212346c6827882fb05f45b84737850e0a240e881d506ba14e43d6813889df376c08444bba0d20422024c32707ea0122193c46108ba1afc7494049809202ec1db837d064e117c222876d0eb209ea165c67b10c909ee771840107fe373413d845f088a13bc30c85a70a52090448b82790596007213dc40107fe09ec14382890976074c1ae87550a710c9e20083ff1976012405d83b706fa216c19380411c92035412b8e07127e0a145bb87370aa234aa49fc1d503fd0c9e05d837d064e16d436985df11c60d745a84327850e0a240ea904d04b20c9c011485b876e0df435f874304f601047f3818501aa3934260825703a221fa13dc7c304f51d0e30c85b50da6177a13dc287051207440e981d50a721eb47df4049809220f47c78b2304323cc411f404982160124230845f07fe2d34084885b1b9904261238109047d012649e804908ba429c10c8e92809302ec49e810b076e0df46e6817b02ae062413d86bf00921d0c6f1415786fa05ec0c480491d06393401081d102ad24f6123823f0aae39ca495c4450ed924a6245853910fd212e28380d51c923a9a3d8cdb30f620a1241bc4ed0f59204e0238e0e845f20dc4258225045631fa113c813045e2ecc1138cb69097212c64e491b80ee01b4123491783a60902487c1a7017524362908edc903b091c12483f508763cc42418f5d0432397a299c6fd136d0e661cc825506fa36cc3e1881d11c6177c1b185330b6a3a6c04e82cd025e08dc0b781888e8706343a1490b90fe13c247fc533059a0edc7c348fb9b9a394426148e385121574141487f9dde0d8a3d6c4891dde3e1c011431982fa14e418c429d8b420a723d2c3d10dbe008c2fb86c48557108c20b8bb683bf182415540bb8f5a02ea077c4d515a102ee28781b3017603bc0ef8f9c84cb05d413240bb8f4a02ac05d41318a0a04c23d2c50f017606cc44583a70dc219a43d240ef81de1eb628781b3017630240d98175090612fc48588fb0dc117b61c08e6481df03bc28785ed0365173e2c28579087903be28780bb0b9e06cc0ba848103be0fd46ca86e1074e130c27284890f5a19f407747a582ea0e2424981db20ce009c330852b0d56400c36f8eb68b9f143c0d985cf03be06cc0ba87a50d7e21c61fa8b608f4b05d440f45cf928e143c2e781b28e270e042fe80ab189a0aac36283570cee1aa40ee8dbe8b9f02ec604850f0366173c47d850f0dc2037444585cf08b221fa2e7c50f0366173c2f6cc090175173e82b85ce8ba715ec26145cf8176430c1b585cf07620e2c1c684d51469173e3be87251ada04ec3c087151116037c0d085cf08ca32ec1fa88e303bd173e7fd811283bf05d42f641098aae)) (q (ReplayFast.packedGroup 6 0x2164295c6030a5607fc36f88c490b3077c42586c490ab0e1400585d50be9095e12b8f90909719dc45d8807204d21162828483116e15942548ec50abe1aac32c83ff03fe008c2218d68907f0d641ab8f60906f0cdc1cb48338bee1af2104c209058209647b0482984c23ba2356c3a10ff214ac35682350d991a6e25a869a849309240a341bb837206ec3b8481d961228345494235870a19c42c582349033076c00e427f870609fa40bc50109511ffe79088548b0f161c3bd87d5871a20ca3e5c3791ac91f0e2e087168f830b643b843c7868240da19dca0d06763aca113c38d065e0ae41e3822682cf209c0b347bd84c21b32076c0ed0c1a11dc6b747bb85d642f23d8c47316451eb628c8d268f4b112474247559a8e10645e1474b91f22ed23a1c651067e336a39bc12b0fa9197e328833d217d001e29080068bef196432f853c800f17dc003471d819227ea387c25b00391c062f38e7a84130b041d08b4f035619fc1048dec8d8f177435585d50b163ba429e45a584b61692358c35d06a60bda354c6e70e1d1a361c5838f130118f62338ab88c5725547e18a1887b714147ec800a814b0f6c05285a3087518967058873055d17ee6ad8141027a1fda180c5fb0601186630380228b4b0e7472044f581e613d22c1c0e901da00722b8c6df039113d623e8f34898b1d9c3ab81f91ead12861c88fa683c72cf40f184a688a3037c223c159073311dc7c741e18bb23bca0aac66502aa078203ac4830bfa0fd485e8fa3117e359c03a42cb80a20b2a1cbc393118d082e367820a86531b3c3d2431f8d9e1ef211bc237063d0c9e00b8526863309543ff423d847a2d62186c32f06190bee1c789e285e70dd45af42f1883211420e5c381039501d6222807484f30e341c7897484e3005c48e425f8d9e0f441c1825f0356139435b85d7037a1b7c806407587ea218403a81bf10be12f212fc38303561ae2124c71d0019091e23b8fa284730bec2e08b6c844f0da43eb41838306366a105ce5d0cee1e92097c44704bd008612a820a802f00842e880168177060443040178176008400b825506fa2b9c3068ea318260a0404e86770b82000442b82cd025e07946eb90330505085e00090391ee5042658980ad0b4a373421e40b99b9a085c25f40718af612f2037cb5b03a21f2c0c382f3058201c2010c0bb213a02ec113810901720e6c1be8239004224441e48b97008a06140378861015d089e0848249048e02ec124839b0d961314711810900420df44a38271044e02640c28187014638e46ca892903ba3e541174249821202e405d83b702120084369824904e209e41fa80bb004213e40d381851b2a130c27586bf0d0242f47ba846501be22ac2b8889284f32e5c44f85a91146154c2ab892f16e509c626a8912849300844a342479c462ea2120c04707cd08e62d7889f0b52155c288855107ae154c14284ab04ae3a0a10bcdcd05e1042605d837d021242d20bcc6811d3904260bc80ad021200845a5894682f304240bc83f5103a168c3ac81ff091209c20bcc10902f2082405d823906fa0e5c34085a70aa205ec10b4239821205e4103820901760df41cb824903aa074c00f831906520e64722853a82f3042411f824703aa05e411f81d5094105e62d88e9c8213243c05d837d0472006c08480771c1a303472a85831bb6007c6cd852d059a0edc13c4109821202b405d8239121e24cc0368e551b360df460686190a1e12041208103017a02ec1be8583003e303400d83ff064e23fc2ef4109921e08e424780bb047e091c0ea81d102120fd42ce8178864f303400f88070d6229820bcc37d073620dc0bc424186fa30343a18e5a8213243c11c850f0902042211cc239048201c6038818511f5090611c80ad048109de6f98b33050909062878481064e02ec1db850f090208e41ff818501420df45bd8241047a169c30c8e4c848309043e581d5106e1b7c2604179897a12fc36f81790f1607944614239817609dc05d850f09020edc11c8dcd1b42118477c84f4847324f411c42279c461a3411386c72051187e0bc889c8473120411c846087f70fec2d445e18c3636522ddc5a10045160e7148e550505008605d8021162914ce12c9034898b0e6c47042718cf609c21ccc3971c0d09c60bd84c48417082c138801f06c5008601085d1073113d635f84c4873302ec01084f5207a0df442b86d30dae005c6098ea301f2363400980d5073113d605d8de100410a0612a837d0f6109c6164820d09e902e676c85bb2149008614080b908ea14cc010827b214a160c24188611cbe06040c2867d172e10bc1384583850202ec0d3846509aa13e452786fd132915c61c9854a8a67008405d81a70502119427c853312cd159624188a88a2315443dd43fb87f615e426142eb887a10e42aa8e30850302ec05c82eb07ea0a0403681a7030a15c472d448d88da2c1c3278af885d702ec1db80b900421b5c1fa843d1646227c746428187ea0c9a05cc0bb0dae2cc405c427b82f60a7205cccbb19a600842d78d00804302ec1be83b7004202e403681a7030a006c4998e550f86366c024887f04f502e601080bb076e0df428782810906069c1758817108a1444246817b017114462d284ef88ea3692246c01b091e120c7d483e30f8609ec0c08dc70c7a12aa175cb4b034e123c24183b706fa0bac6ca8e5f00ea) (ReplayFast.packedGroup 6 0x218c4458c0901be1b8406e88df0bd6340c72c846d1441093e0ba815310c2256211ac235048b133c1084235871a0dac1d8877b0eba0ea428781751116302406f86e101ba237c2f58d031cb211b4516423389f235d44fa4231849a0bca113c2450ef907ae61e82db05be322c0f58d1084130ae41b7877d04121d9c754421f8bfe18d2105c4ff0d3a2cbc38b82691d75082634e877b0efa1dc43f0826683f30e3c6f3877b0efa35e40cf83bf0339048e1c781228027004c007817e83e707cc155875483e7105420e841f177107c65e1840f177903460688ec8830715fc011412d8bfa060a037c12d00de1b3c7138089044d071e300889a825b2a2c0d281c7025a01bc556899911da058457e41ef9da2036c0df8e0281d303a47e641c780de001c096414b86a216e209fc2c702963da2096c1ad15160694096806f158e16f409f89850e4e268209fc6cf07661df484b8725069e04fc0e3412d80de1b3c7118226800f1b3c1e88007025901be0d6806e83c7191c50f41c7941a20744d48ab082231c94784819109be04420dec6b90d7615641cf416187a21b3c0b041838d9e11f472e8ee31d8211842c2821e82c30f6c194874f0dbe19646b8413f8d9e11f42fe820b0c5e175c35b412d87a21b3c46680290bae20a40de40898d9e0222076c6df07f90226448825e80df01bc04480ed158e2c140968aad027e2a2c1c08161074a41cc3ff8183066a275a0b0cb0501da04fc545812d155a2b1c5298de70ef61df46bc8725180e2f443838afd0276030423189d7214a07bc19a86e1196d04fe58280ed025a2ab409f8f8314a504fe56382630d3a0db415c838f065e1f5c3bd8771049e1df446a8105061a0584066412d958e0e3c1b683b109fe1df482487250c8e064c09d87f10f662a2a076cac7071e2c0c5828123142d01be0378089834a2662037c089158e3e0c52980ed155a01bc1b5875f106e1df457e872503be215457b84fd141a06540c98a8b018204ec42c406f81da2ab41b5838f07621df441b872515fa0f2c57b84fd141a06540c98a8b018204ec037860909ae2b82076cb0306d60e3c07683b1070a1df4392839f0a4617746db86bd1b6903b61b5838f07621df43bf87250dea03b44eb8593068208d457b84fd141a064c545813b0d5903b61048a8b067a28342c58af6811302245638a1714961dec3b58d79071e03b45568c07066e2bf40968b0313ae164c5638aad066e285c079860d048e2b842d784d715ee141409884831516078c0e38c94825b301c57e83a501e618347518625056219f433b82b904ba09bc54581ab03b2406a076c0f30c1a3a8c2e8867f15fa132c2688af715c203b423b883e81132b1c50b8a4b011204b42fc8aac825b285c529824d158e292c3bd875d1af21df41c783a11c461b2c57e85eb0a1a0a6c0ce81ed02b20e3c38f832515160adc19e8b6b0ec1022650b8a53049a1e043a6877b0eba35e45818ac706d20e3c04489d70b260d040968aad03de301c09484a1046608c457e80df0bd602040e290a5048e16bc7b3412d8682164c12687810e9a1df43ab877b1af20da41c788d5027e137426f84fd033e06743a88af701ca038c09688e51516071c26282bb04da08c42e585c5019620ca09fc3410b261e043a6877d0ece1c941b488d5032a064c062813f0b961714135823103e207cc0fc8a8b21862394113cafd09962bda0fcc6f10a3e192c15d82e2827f09343ab82d520b502263bd8d79142e041405381f90b9617141708aad180e2bf4357838f06d209343bd812901c6039419b85c104361df4392876b11aa06540c980cb044e2a2c7f58af7027e0222113c337071e089c15c813d0de21a7c18786730a3d0b8650b81f90b8a172c126877d0e4a1dec3ae8d7906d20e3c46a83a105c2137426f84fd033e06743a88af701ca038c0ac82b7025a23941928a8b03da0aec14d85ef0eea147c37786f101960642170c0a7142e1df4392877b1af20da41c7819302760b848618afd0a1a16ca170c77d0e4a285c1b48193032a032c06280a704361dec6bc838f11aa0414545833d141a04f457b8b4b15fa39b4072808981122e720fcc0a7049a1df43ab87250ef635e41b4838f020a3e5c82d80c5019607e45568c0702522bf407282e103261abe26f84fd044e2bdc0988a8a85c30cdc053810505c2191c7d042e18276071410d88d505c20be454542e1844e0b8409e8089163d07e63be87571f2e032c062824d20b6086c392877b1af20da41c788d505aa064c26e84df09fa067c0ce875115ee039409688e501122a2c19e81f9175e1aac5d842d5838a0e3c09d87f90d5e1aac7768a8b067a0b545b387608ff304ec1c787f915160cf416a82e116d21d821fdc3fb0b5d0cee1b5833a908b07b47bf483383e6214235ec505106517de28286bd0bee184612c8b34812b025400e418384aa060a304c47701520fd430482eb0cfa212a304c47701520fd474987ba85cb051417242358742141411a86088b170e84282858b0c131b3430486031089162e66f858b0d7e08d466b861119b121161c285050bee23d241fcee311fa117a044c6e7011114ae0a4814f003904a66bc812885cb1954172418390ba060a1edc48307b5056e19e897e824713fc7bb406f9f060e14053883f00de3dfc0ad88a3113e3be4091852b10e2169a1e5c483116e0f2c42248599b6e))) (q (q (ReplayFast.packedGroup 6 0x8c400940d1906a034207dc6d7202103d62878027058205dc6fb80bf0a5621d47768ea3003e20ba05fc18f0b4901ee28781b3004f069401381a70a1e04048404027804e0e0c0b9810901ea150c0b58171030201ec05f8eb70c1618140d5820505f20b1418940bf8a8606041c18f1b1dce02fc07d8a1f025206aa07dc17102d60e8c0c5856b0a62096c39c40bf87060e8c44f88f7040901ee2a1838307460c2c330865b0a5e0782013c50f034e09940b981091e3603d42a18181004e01ec07d86e101ba14bc32e8a1f0d6227442b580d9017d03ee1808c751bd61ac203dc0f50a860604287826502e6042478d8dc30d6231d449c402781ea150c0c081a70212143c13281731dce3c6c1d1807b06ba0d4c01386b112023d8c31c81550a5e161414640f581ea03ec29590c882e70b040b981770a86432407a852a84cb22343ec410982ea0424132428d9eea0a346514265871209921cfc0d918350dd663684b51a310dbe30084f4854b12b421040258c1619f4012423186f60e9411887dd06c61b7c1528024864f1d2c47c88110e5d0c4e0ec852e86173cb4179835d17dd0bce3878f2c85370d7414d826e85df0dd427c8192856716742d1802282ab2fbc0aa881484e33a8c6ee82b284630d74162852f055908161d1818b0fba06ac17b41e19c023ada094c2051b0103961bd901081a3143c49c4017825208cc02980d1002e265c57f84f901ca06b44a84017802e04a684e80d0802f03440d68016813713645054017813603440298017072a142c86188c109f207842488231010a09c44008957126a3cac12683750fbe1fa46bc81290e56091e19a819c8463142c59d80e50e621c9431541e189f24164072836e81370344029823303c1025604d809483c306b484e8017121225b44cd8b91046226742e086d308263e6a076c15910610346044800501c6014c1198997158a0e541b580d116020ef426a8d7915ea35ac0a984d902b220c456f40d189aa2bd40558e268113034407680e30112091c389824709f20dac02983950a160bbc6bc819f1ad6037c0ac8153090639a433b85fd1c3e11940f042ef8ef616341de8a1a848f142c1b58053186e41641fe850b06d6014c61b9059072a17f41cf819f01be091c15ec4d509b22b720f0cec10a52199425440ed84ce034402980ed036f136417740ed8a16005c4a0882314010346119805301c60bcc1e5815309220f04185907b071a0e2441290c313020cdc38b90bf1d76170432380c1095606dc4b68381064e03440f0828907c609640768538836f0db47ff877d0e4a2f4401a838d066e42fc32487170a8a1dec3b5875d049a082c2e380c5057a051c0db87190532000c372867306250f2e1e0830b07950ff623e80ab0bfa39740ef86330cee070a1e5d07b071a218c4ca43c1861626721cfc36b072a35e43bd858d077a1354511432989aa247a192c4d512dd09b66bc886d031109263ef87e91af21cac0ce859517a1039623686fc81c7014c194826d158a0e5428584f906d626ec1d8877b0efa35e4392819f1ad6329407180e5025600d41248491028e1c6446786e284931354473824884db014c194832504da0e7c1e083cb07a313640758ae287970dac1ca850b09aa13645888aeb077a35e40cf84511ad50f061ca850b09f20dac65f89bb0762119c3bd877d1af21c940cf8d6b194a037c07180e502b204ac01a839909aa051c38c88bd0dc50efe09181f8873f135426c8ac305df2ae4075c48307ea11dc054843907b2178422280eb08b909b6194832504da0bbc098836f89aa2be2177c053072a142c098836b197e0ec4233877b1af2067c6b580df02b20e6417743298466265c1198053064a0ca44c3899b071a26ec1b784d9090641ec1b583b10efa1c9465280c1137604ec4ce8f770f9625b44c784e708c60fd423b80a90f750dbe83d89a32092125c4ca432984660c2e0988f8c85e708cc4c3405380a628ba084c14f0311014e19481ad049e08cc185832906de27a44ba82f30a16248c0a9837b1b72398c23286471e3a40bc255856300a62cf408483e286df08cc185832912ea142c1bd84f706de12441cf89f1109e24641bc846d0a261ed43db8d790e4a2cb416089e70726066c19a819e873f29543c8892286df0dbc26a89ea86df135452e879112490da639283c0866b018439b8192865308cc18582a712ea142c26784d909aa28fc1c78b63033a067c0ac80df0652054c4188a46865329641cc8a4886170c2c2678a50864b08cc153430d9c3a292a185ca5702620bce26a8a4e85c3190c1664233834e08ca15dc0c913e908ce15d823314e50aee0d281a704660aec12f42d58d9e389a15dc50f034e222c0ba8c09057604c47ae86e108b2037215dc017034e302444580df09f203bc16382bb034e2502163c4d514050aee23687c4855711b43fa429b83b236fa136c13104cf13545614233834a08ca11ac33714d908ce1198a2f0466248c119824f13d20e9c1d484f91ae634f41c58341099e00141c481752186124c8508e2b136908ce1198235125908ce11a824f046508d613382350752133c26a80050262253a133c24f046a099c27c8d7504d313545094267875204c412fc4cf000908d611a824f12ae0e345ff8c09010908d611a824f899e0c9a11ac245071a08d4185864709ee0dac1d8877b0eba0ea42878175049e) (ReplayFast.packedGroup 6 0x35e43e584a7095235ac359815904ea04a209ac053112e295c267816114a1049e03d800300fe0dac27c802512ea25ec4b68279049a16344dd877b0efa1f84096899d0d3a1f04352407f800603b41d285ff18ea3f34157825d08fa3b8c760807f015207bc093407f874a3f34230807f037e3b047718ea31d3e1fb42a686df07ba129a098c897149903960758f368007000c07684cf036e2b12062c6f10f25022e03d89868007039450c80ed0262022c072800307a22bfa001c36b071e142c0828025099a29542c68cbf13762a3446e877b0efa11c40a08d7902221e846b5819f018a000a072c13101da04d426780e4826b03b4098838f0246292c65f89bb0ef6119c09d8d791ad60564267883108ca2b7c57284831eba13042b28b7b0a0a032e35984a8811704c4076808b01962862069c2fb02b220ea065c4cf026a032c26c80d3156603ac55240d396962bfa065c3a506d60e3c285832f0fde032c17d877d160e056457f8725090635b47ae84c1027613642c286710cee1594571829307ae07b406982b4826b0094546408b826203b426784910116039607280eb1429039665f84671411022e1b584f9051e0e3c285810501ca292c65f89bb0ef61df42338141027a35e439287571ad6067c6528061018a1fdc07381b9036a223c45e871120b602a438186130116183458e413181da01ec077c4cf132e03ac26c898e81db099c07780ed026a04c4096889715f5032e1b582b9019504d601284d5150d03b607784f9026a03b40988a1281db03bc27c80ed15f213e4098813481db04d41c78a4b0ef632fc4dd8d7908ce04ec0a28d6b01da2b7209ac02513ea142c012830d0a262a3452584670ef62a1c53d8d79098e35ac2238a8882630e3c11440ef80f63e3206ec0dd140628344f940dd85de2b0c0a28a7281af16344ba407b834e009403d81a501ba03bc1688101034208cc2fe80d7099e12645a5887109f2136455c8a330fe22b9206bc02500f6069406e80ef0342113c7ae80d681df17f41d3907f05a21d6c44585431e36060472b89d11e89037603d81a50a1e036407781310bca1b8406e8d1317d611640d08085099e3d74407413181de01ec0d2853701ad03be0d2888b01ad034663184b319d9032e197820a80f7069426a807b0466032c06880ef034e222c50180df1f8a0aac3968ad10fd60b446d18ad281df069406bc4cf0931032e03d84d5034a03bc0658a13046613e419e8d3c8197222c06f84af0466065c27c891f1012249419e838d0b1a093475d89bb0ef6032c062813d0eba0a7c14c85eb1d6e1d64338893701ae07dc0b340ef834a03ba03dc1a5099e01ea077c3a904bd03460d3894280f7415c24c4025859e00942678016804b01ec01283a901a101ee03d82d500f6239409880ee8253133c58040fb814e3f7204dc7df0fd235e4395809a81df054c28286631fd60e9425584a90ab6121429786cd1dce178a012c0ef004a06b479b40f58ef6009e3be8725004d03be03d8025026204d204dc19d004f35e434e819f03760cd2012c0270a1e06cc07d80f5013601ec013850f099e08440d985e502a60dec01280ef025240bc17b89d103b20b1429788948253199432e861881df0a6c32e86b0813701ec331815301ea0bf4594902f0d620d5c16282c303b214bc07f82b080f709a40138f8d0136423c03d40e5878a13e41c7850b1eb626ec3bd877d1af21c946b5819f1e12018409580cb018a051c073870d0e31026e04d84d5078a0e3c27c850b051e3d6c4dd877b0efa35e43928d6b033e3c2409580cb11921fda04dc07b0a161354072809b035a2b0a04dc09b128503966dc846d01de026e36980e480f701ec04d802712d9026e094807b0136206c509409b80f6026c19481ad058d04a603d809b026a248203dc129106a01ea07dc37b01f501ee04d807b026a091203dd0c300f604d60d680d080f7142c4a388ab00f602b41c988a704921eac4ae40ab8a5621d204dc129020a05c409a84cf0136052410880e5120a02ac75186df0bca181a09ac1290a1636e42368835026a13545884135891a398a094c0271f1903d607a807b0252054c7f586630b320be2094c12901ea251c267816b12a104a607a807b070604a409a8695029a0e2426a817309b2142c6dc846d02aa2baa0b9c1550135053628584cf09aa28743ce8b0a826b04a409a838901ea05340aa8f9c829b0f140944149878a0b1a09ac3c5201504a603d838301ea02040138135064a13e41c4812901923f1437b87290d2a1c5408a846908da05544c8407b80f603d426782110712052426c81551299052607a817102a6052403d84cf0422250481f8647004e05cc484850b071213e47a187e90ef2144c0aa82a1197501ee0b8815301ea143c0b981e10a1601ec1bd814d207e191c73181550ff636e20f0c17302e2054c07a8027054e0dec0a6903f0c8e13640aa8bd682e705c407a807b06f605340aa84d9141105c607a82450712055415e416b8712055204dc4d5013505561cf874882930ea403d4129875204a4861896282531bdc1928d3d112504261608177017e14aa07ac0270a1e03d480a81b281eb03d428780271bee0e9406881090292053c0c0860d1d4619347a382f3055e0d7410784ad10d63c6c6f58b448213034407a850f004e37dc1d281890c1a3a8c6ee8271055a0d741b088751202)) (q (ReplayFast.packedGroup 6 0x1be001806e855b000c80f42ab80060b9a153c00312290a860018d92813f000c04f429f80062a4214dc00305a50a6600185bc852b000c7e742938006413a148c0031e510a3e00187ae851b000c6e4427d800624ea13ac003124d09c6001897884db000c534426980062c12133c00312a5099600184da84bf000c584425d800628e212bc00314dd093e0018aac849b000c551424580062a7a121c003156d08ce0018ae88463000c4ad422b80062bda114c003134108960018ab0842f000c567420f8006296a106c00315f9082e0018ad48413000c4c24205800625f2100c003131907e6001893083ef000c53c41ef80062a5a0f0c003142d07660018a0483a7000c4e041c7800627220e1c003139d070600189e4837b000c4ee41b9800611ba0dbc00312c106860018af0833f000c570419b80062a0208bc22b044a31f2025cccb1936087469a402180420c6459280fe80433a6c010804b0402074c1438ebd0aa2028412140d58bd21912010c319004209f4100823f016b02d408b876c8097180474d4021863202d474d8255073a066c010828516ae012c0e080d51c7a160a010c5c10bb20004010419b9d360c64100825501e602d41f98dd71c961db41a481d31d7a15441214019803211145ec41738cfa3b0a0b8c1c104de0ac20b7c5511d7905b61a78efc82d7000c529416780062c0a0b0c15501b9056e001899882ab06bc0a48311029b000c0378b048293000c54540f5a06e0e3c27f836b084a03d417d4147800606bc0374141874a183407f8fcc827b1afc09786de82631b043408b8e82130e940e482ad04ba1b7a077ccd5199e105c0018cd5199e30cc3c384951b81039e07389e10ca226fa073c64f0caa270a071c6930d2e335206ec003158d034e00188ae81530e2c05440bf8006275a054c37304120eb2046c00301190276202808e81130e3478a905080ff143461b40758996277a010c255073a381c0e08255073a381c6d7820d0042070c1424025870202fc08482c11dda05dc40c4003804a000c127406186fa3a8c306809d042e01fc42b40538afa0caa013c3670d45005e30081c701e630e2001c0251f0606b40a38003002e009c02984cf00ea0e5400180a906d60ec44dd877b027609b200bc027034a133c00b897a804f06b40698003004e0e5426a8089099e0182044c50b06e20222030cac301d62b12013c027035a0372013c50b06e213e4082838f067a009c17d84cf1d76037c059815900c226ec1cc80e7028204f443786a881bb135452080eb099e290a069c1a509aa03ba03aca7701d601d2044c0a9067a034a03ac4d514e9000e0128f830005009e285838f02b5000e013814d09b2041403a81ad0006022406e8a71099e038a06ec0530a16133c00b8a85110607e2044cab9112e2b9203ac1ad09b201d4267801714f501d6013814d09b213e4012810509aa01d40448abf157604dc31e8a990336133c0ac8161157902260a6839509aa0dc401283850a16136427c88cb067a133c3c182fb12fe1de40ac80df0a26119456f8b7b214e0ffc56e84830052052203ac3710a1613e44348a3d071e232c19e877d05f63aec4bf87250bf5009e0d6814d0a16136427c815502ce01d4029839502d612bc0448a8520d629c41bc842505f640dc01380dc80eb13640a681ad02aa059c285837109aa04c41ca816d00ea1a7444b8da315322aec3ef87eb0572120c6bc85fd01721ddc0cf8291052a329a03ac4d9035a0dc41ca816d059e41ac26a850b15822a9c57680751196208415c8e690ef6029c338876b0dd2274a0b6c16d112e3c020b6c4cf15dd059e0b3816b21862d2c26a8a7c82d7133c00b8a7e82cf13540b38abb099e2d2c55e4167912e133c5768b4b15dd04c60988a3c829b13640a641619cd219f445b885482ab0c7c012414d834a263a0a4c50509520b2c2524147899e005a09fc48b0bc104de1c28505037a1b1c1c285f6826b014c518400384c6000a00bc2cf002d04b609b82e0819f033c12b412787220c3a072c18b10f903761b683bc81af13ec431407f86ba1efa03dc6d10fa5009606b800300f6039403f896d0a1613e4012891d1432286c4fa846d0a261f443db400381ba000c093850b025a01fc07281350f3a3f143918d79099e0844430815902f606741c9909d155d04d6001909d01ba04b4072807f004a049c26782110906397c338886102b22d2c496895512ae24d484d839309d104b626c8127000604b484e850b0f3a2b8a096c07f09b22512094c84d190d049e06b807b133601ec072807f12122e444ce40e58006221c06ec2690006427426a80dd00f62654285879d15f1037626a807f129d035e84e8002811705bc0bd82cc80ff06b4001407582b20cf417d4003824e01fc06b800301be03cc04580750a16009406e87231af2067c1ca88b48117035c045407f81ae2b24001807b01ae01fc01280f3130e142c06f8a3f072a067c398872501ba13e42a580e50c79049e03d82a681af01ec28781b306d6000c06f8d7f00f625b403d8003004a25ec07980d70efa1c9450680ef81de2652076c16d027d01fe50089870a1625044568db8800701ec28781b301da000c03f807588fa133c26c8ac500ea2ae203fc00301da01fc093838f004a04d423e812d025227d432f8a1a825317f47608ee308c22dec27c838f0b1a26ec3bd877d0276) (ReplayFast.packedGroup 6 0x3627f850d071e0db434e8b0d07623fc46cb90490ef61df42e18d7903761c940ce870702c605740598035001a033437786eb00fe094c22087510ea618dc16c82be81f30f8c82183e081170c040b8406186fe3bc2027c04f041207e436b86d3011209a403081490b260cfc66a406184362ad43a18148809f08240d681f906fa0e6c369813504aa37840308ea3044e174433b8857059a022c6eb80f911c6141c027890a81f309541be8de11d46089c07c82810262424442b84ab1b1a0794800813f04ed04d60fc86d304d2069c0ad81f9026a195c0d6826702f20d2c0b590510fa21cc20bcc1c5169608aa09ac1c5034e07e4369839b041206b4133837d040a074c0f7813501c20e540ea8e6d06962d2c0bc875901aa2d442f4829f040e180c29a835d182a395447141d589fe0de434e87310e4a1f844d581950d4e075406085c10512092c12c82610e6907160d381f90da608241be824f029209a432883730d3a0ccc15c8da309fe1f7c3f287e90ed21cac17186ed038a0304141824b0ee21be41c98270841306b40e041f983f2427404f41f9835a099a0fbc6db16e903560bd867b059239a406a41d986da0ddc0ec41b781ba0d9c0a4408d8366022413481b71b8a023436e81c7174d02360d9808904d206dc6e2837f0dba0eec1ac8343020a176c14483f31caa337c04681f7183203841048333040907de12e8333026906de04482d104d106ce13481a180de099a0cdc367019204420c9c08d032505d601381b282af34143098d06828b02244ed85cd135d043e1c587ef065e0ae475d877b09be1dc207bc0c912890146028880c81df15bc75840e581922802028c8f100a2360a052c5011e0d023e2cd85ba810f11ac044404f89d6110c36f8898804f06a4013400b892a002a024c14509fa08aa015c1a504cd009e0d2905702ea069c1d385430092207c06e80df0ce2009c04683890cd209d413e849303120dac0508587054d009e01381750a86012482b90a10056028402790c8805700ac0c58175034a150c02481a701ba415c14881b701be053408780e509e6021c040808f1cde1054667408f8522066c12687f10e4e068459b8232810f05d42a180e5034a069c06e80f7029a055c27983b30efa1c940a24027805605d40d3881f0cfa069408784af010e061c0134087829a03bc2d785ad05a2154c66d84ab053d009e0d39057034a05d42a180490056062c06e8291036e03dc0a68157004e09b40438b9c8057062c0ba81a50a8601240d380dd20ae0a440db881f01ee037c8508677029a043c25783f51b2a2184272848b01ca1d2421c8b8d08ca39bc01582ab004d00ae015840504360294047866d0dfe38bc1f68d1b1166348a0dbc27d03f2197c39381b7166e08c20c9c1f7048a1c9c10b414586d6064c0a481450455043e0ba9001021e365427280e51115043e445817501ee043c0ab81c2821f05d48008331091612fc06f81a7034a06a40a68081030e399c7d6835106ba132406e855b0ac60f8429b8e4b0516099c1d987810e2a043c38e826910560782155c0dd02d64084127404f809e08fa0e3c0c903c1070e7098ff507c105861b58160804f070c0e381d3037a28346ce802684db0aac19d823284730e048248d970c8e08e2110c795044234e430b8d3284431e5411086151a610886309879483e307c420f841d081a2efa0f8c1f1084610446a841f587421ef20b3ccb50442012a07ac1af012902260b382ef035e25540fa8aff159209b4179816701122a340d483a1133609fc1c7850d01ea2c1a136c16701122a341b5833706822abc4ec81a90742266c13f838f160e13fc6b9807f1432008452a41f592aa059c0448a8d1592430c55782c307160cdc57c84fd206e2c1c14685030706234c12381a911121aec232865b1336295407087c504da2862044c2cf011207d40b34089951a059c0d782e715fe059c0d4899b071e25541b3833d0cbe0224583882d14a90bce16184cb15f10b9e0b382e7067a0ea41b3838f07561df43928a0d15f22d2c16142ef8362059a161cac9155e0b0c546838b0cbe0a341c5865f160e059c0d4899b11da002457f42c3955e2b2419b838b02ce0b0c17781a91c4e266c58390bf106e191c702800485df0b0c0b382e715920dac19b86a30efa059c41b800510060a32173c1a913350b0e0d7816684db077c40342478a061e12121c50d048d07d60d88ac8806f344c0fa8d0c803f00dc00f836106aa00042e08fde844f06340d680ff0002170400789ac829b03740a681c1811a099a0b0c38d183d053619e8148819f01bc3704095834a3e0c163800306d6401c0d28f83058e000c0b082e7012a05346c2864705dd025617382c71f0605840d680cf00de0adc1ab82c30d920254338822704da090c62583370ef61dac4d89023108a0702113c16105ce0b1c1b581a51f06000c6c28f2b0c8e170439e8293044e0eba177c36b07022cb43be8b4f05260eba173c161035a01bc16083a10d9219e433f82690702361479586470b820bd4308880482c306b40b041578906055a170c38121750b562fe863085a70db47bc42cb856a0b1c15e814c858f06b406e42c588fa23ca15ec36917a10ad60d2815a856310cc02383e4855f09ac0e7400b882e1e1c3d382648013120c281835b00160f6c27885b700121b7c2fa86c50b023b12001c0030b91)))) (q (q (q (ReplayFast.packedGroup 6 0x324a017c2210302017c616802f013a031c01c815e818f017c616802f013a1bfc71781e48073363c04085cf01fa320c01c83e902021bfc3a2855500be031c77384af031604da063c2ff0646031a0c5c6390dfe38bc649826d0daa062c2d4422181fa320c2178ec683cb3154259826c83c3367c25f41379b1e03f4641805f0102320409b842f036f1a64644413787d204042aa826d0f321ea413286970922323c093c639024e370a07ecd8f07d202041e6843b0af210e407e847f0066017c09b821b0b4622cc04e8c8f0dfe1c1431c8e2f0f52008c0c5827704ca15b42488c8d1bca16d428186bf03c9062e25784b30d0a315419187e6826f0fa404083cd08763b5c0af40fd87d202041e6843b0066017c07e87890f2638bc3848549013a324410d8579026e38240afcc8f028f1a5c640413787d202041e6843b1c5e1524648821b0872017c3118c8d0ada09dc096c4b318aa043e6ee898a81fb0fa404083cd08762d0c647843901fa086c059810e824f05e4336410f8aa616a476b852d192212c42a487990f5209942488fc702f2199a07ec03300be027437f8e2f0a92324464982750ada3b2a063ce7918f502f60bc81c1035a1b82059c62d1925012603f80290092093c059838b01f90126014804904ce02f406380fd8cbe0522063c07f0052031c03f80290092099c1c084ff017a0d041e388db11d608aa063c3c3017d02f61c782b48093041418881c1029100a603f83a904d2051c0bc814d000e0ecc3be8725009204dc0a382670112027c0f083a7031605e40a4824f05720e2c0a38267075205341d9877d0e4a01243bf86f50ef61dac3ae81b7070a009c002867504e605640af854301be00a4096885706c605ac12582510df2043c34f80c70186049c2c786530d3500a62a183a70316141427880bd08ae1b3477380fd089606fc25483a70d5600a444f822083c3051c738400784d2183c04683a9028e1b3c0038e23000a132c115407f83c20afc161877d0fc20ea41b5807f066e0cf44fd89f503520e84861896d03e600141c78a1b1e9600d203fc2c912da0afc48e81e106d60b3450d85030da220b44f4807f142a00246bd825d14250b361c782bf123a07841b582c30efa1f843928da31e9642fc383803513ea284c3238e05101d0b260d481e0858707840d4836b1df625b215fc1af03c10af623f81f684bf06c4133422985f204ec15e420f96f614f20dec229041e08940de825f0a1a059442387d4830718e40c142bb86d601fa158c18f031a1d22155c04701f10a9e02383e105231404844428b97aa12cc5ef428999ca08c4677428384863382140c4050b2d0996202826484ff10141e9427d880a0f3a13bc40507e109d620283ee84e310141f5426d880a0fb20dcc4050371009620c802484c3105c012425d89ae009212cc46b0049094e20f8024849b1344012424788220092121c40f004908e620680248467102c0124231880e0092113c4230049082620e8024840f164401241098bfe0422004c6d1001105062ab82e081df00440a0401788fa005a031c06301dd05be30e816e840b155415841f9848e05e20f9c27f02f1026e27f809a82230d9c08841eb859e07aa0f8c4ff0f9507be20a802483cb1aec45286b483bf06c404f826683ab12cc2588c6a83a7318425a8cf4838b147421d4087804a071c08280d90bca0a6c240808717ed06ee318815712a906ae318808902af33f40d58156821b04345d241ab99fa185430b8d0e834707cc21f8024833f3354669861519b105e603781c082c701cc22480a50805057604a8266820310f40f88024817b062c27880bd034503de193802480f302f403c40cd876e0ee41b140b3812a0702012c0b3004a2ae2059c1b1033d00960cf81af033e06a4012838d019a0dac1d8877d0752263c059800501ee040406b8adc8203033457240f78356067a059c0cd06d60094059850d00fe1ff41df894c819b067c012838d06d60ec43bd8d79128a03dc0664025804a291a059c163128a02cc550819f0ee60222059c36b07160cdc1d5877d0e4a02cc57280d7062213fc415870717a242fc56e8a7b1412030409d86471eaa08e2059c19f0612022201ac3b10ef61a740dd84ff06221df43928d7904862c32012c025033e20b4572402589fe067c7db8035071e00947bb8088806b067c0d78025033e3edc01a8991120e02cc5c88992816720b40cf40358202067a012c15d033e00947db8035105a284201ac0b3141d00960ae898f033e0e942718fb702f204140ae83a9071e071400280251e0a1dec6bc8c0703a600d457241d395e6197c5414025871e0dac8399045180e009455041c5833e3c143be81d3100607120e9c19f0efa1f840e2870b15b907161d284e315c906ae4018ae482f3067c4168179129a3e0c5084179833e3edc4a281791f06283a0bcc94502ba3e0c059c0b312d504066e789830202183475185191f31058e0d7819e82bb06a40cf40f789fe2b9426e819f01ee06a44c740f7833e2cec4168a46819b1df439281050a061a8465280f7070a1b4444484e1019a263a09fc2bb125904d64a781318192284a07bc0f7141103365728a47033e140c1c7836b075204141d88c3700fe1df426e80050ece35d450486d103be0e1408d88550d761ae45508add0baa06ac1728a7a8167048c5044035835e0ea4131898f000a) (ReplayFast.packedGroup 6 0x25404883a10d823b9c78d85e70589018684e809100c2082a08fc60f011a0e84003828f212d03d61d480aa8123183c04890a901190246115909d015600e407a820101220ab414a90be81eb03d40558245052a035a07ac393110a0372048c64f132900e684e81a50382183c055808d09fe1a84133814d053e064c58b8038810f059c64b4085824a00c4739406583aa074a031c259011100c60318085006216840ef847b0541018e01885511a26021c04280310aae15542a985a30436018c0998121005e047c67b80fd0e76019411d87451c5e32b404880f51a3104860428031010e168c2a985550aae018c2ab8555005e306407e81210a2207145f54133806215546754063889e1134031823b025333ac069c0251755018e10d829719d632b40948d150ade018c06981fb1d3e0c1461341298e8e37bc08fc02f1e46345a07ac5210a4a39e473a819a81a715bc0318f111805021e0188cde810b00c40b88d028063021c28c803080af37d45324031810e154c2a881710aae15542d085a30a7e015c018803302c6029c0428cfa806314fc2d185530aa215542ab8171010e015c0b180311146034c4978cfe81a7034c08f851081a703d42d185530aaa05c40bb85570a7e00c42a8808700ae058c39e892e8063098c29f85a30aa615542ab8171010e321c47885011fae12ac25281291b42377c0db845f0d7e36843f68ddf01a632e46a58bb70ae60c1401840d39b42377c01280d30d122f12094c3150a21034e6d0845f1bbe1afc5e3405781a6098c36c81630436015c082824d0696009c12e899515f62b0c27f886704522a1a02bc105190e23c47eb84ab030e06dc099817f1c5a1fb43f187f30e76015c1f9845f0e8a1afc0d980911171034e36c810501b204a40c540878b4605c42d081f904ce083406982170da6021a069c20d03f2099c0b880d30da6085e0a68cd281a71684069420d83f216842d1848081a7013c06941f98b4206b406741e584ce013c06c81c717c10716135818a836f34740128bac82ef05dc6a441b3996233143458cc6807f00fc1ea419b80d62de20bfc17f176e091c6a0417f804a08c45de4177804a2f120b8c1710b4202220b8c1710d4215442d0817f02ee01243708b6482ef06bc0bb418b80fe28020bfc1ad02ef05c42d182590aae154c13381b104b2250412e894f205e0c4449641718b4609640d985a304b206bc2a8855312ae058e3688ed282bf198c0fc41478da2388a09bcf9505f241542d64133990e3dbc01f8bb6824f049c6a682531775049e0f780251791049631085ae8157049406e806f002a05541d086c90cfe19e404a81a5024e183c2fe9097015604b2079c5a11ba502ae16080f302ee3ef4074817106a602aa096c003025a035c146412d80060dac146815b006a0832093c6e1021d049606e82670382053482583b30efa05ac024819b0291043e2f2829b1a2502a632880a881fb33ac67b823317550336080851900f301e41238bc1044e355a063c24704622e7a05ec28904c20a0a059cc6d096633da024c04901b901b60368100813b30043ed4083979609845dd40799796090c5e040618996085a02fc6dd00c1017673b845c80b714042418f5d00f213c201cc2570cae0892019c03304a607bc5cf403397460094671402f80b22e4c017822704a6091c0128c89190e3214641857b016619ba017c02f190201645c9805d18f6017c642858900b6315434b8691191e3844648402f9b1e01645c9802f01063afc644803900b22e4c213842b190600cc459809d191e1c142a987a904ca12446f288d3024d020e75f8c890af201645c9821b19021a5c1118c8f192631ec2a986391dae189c01180830c0e3b62041c059172600be0178c8480b301f402c84331d8d016603e8059085a3b1a02ccc8500fa020c21b80590ada15d46468c7b0476320434b8c8f1e72324a02ccc85017a1e643d48c8300b201f4063849504c902f602c827100f90166640807d00b2321421681b6810701f421a8ec680fb01f46428243191208c459c8c8280fb2cfc03e8c87017a11e40418c8304c232242bd85a7167e01f464380bd0106320c1308c890aa6057a041c047010502f603e8c87024a02f4644807d190e02cc24040bd84c2320c3e78693191d020e1f184090a42058a03ec1ef0412320c20d8c8880733b1c126803900fa10b464280598966061462a4039849a12bc6c7803918aa12cc642842d08562e4c02c8c810d2e323c4698de502a620e201cc039010501f66c7824d1d8e2e4c0178c85084e320c2578059027601f46408c930d2e02f41658c8f107223040a640c7830e30b2041c185172501f6012842b004a183c643803303721e8c6de84cb04f901667fd8039805e321474f8181007100be0178246807300bc642807d084e320c2bd8081167e30b4640803900b201746028c7b219211546ee8323043205fc2d18ee71b9e03cc15181330d1e033428b814c807300e46ee8083043622cc64740399902020463d823f044622cc1788c8f0a7e151c31c8ed70a12322c3428627068900be6c7802f043604b41f48081026e031c01c8100818f00bc10d8d8f021e04dc017821b1b1e0fa40a38c8f1dae06c40d78005057a3d746f2402f990200bc34b8c8e805f03f464180c7005e315425981371b1e0fa404081c5094610bc4698de4818f00bc06340398a32)) (q (ReplayFast.packedGroup 6 0x31c097804f023e014c0318d2a80a70fd40298100823f24342a8816f002e177c2db90bc820312fc0c2810080e3005c092807080a71224275812f026e013c1fa90bd1d7205240c28053015a047c01c414987ea369415982ea826f02a424180bf01763162097c04f0ab204bc0548483019e187c35585e51732177c752838102a61e2c1af8eea825f2ddc016805f00ed04b6045808d130d016604f800c809f04b40c3812f028e061407d808d0b8204dc313807701ee045c2798de5047a10b417c80150292013c02c4149951e29cc5368a6706da1fac37d8ffe809f0c5c02781ef199d04de0978039026d051e241810a826f0244097c12d030a011c2ad83e709923d72096c12d025e37ec04a80ce825f04b46d286270c3a109c8298076825b068c31380f5024d047e2a883fa8237005c09285d2823327345668339002a2a72001c2ab0005045e0f0800282230a44001410f854e000a085cecd0005016e02d8002813b02740014109902e000a082cd9f000503e607c800281f707dc001405180a2000a052c0a5000503de1da80028013002400140f58f62000a079c7ad000503b6314800281d720b400140e98eca000a073c803000501ee03d800281bb1c6c00140db9092000a06acfb70005033e3798002819b240c00140c791a6000a05fcd83000502e647480028157046c00140a98a02000a04fc1af0005025636a800281271b44001408d8362000a045c1a90005021e23c800280ef146c001406f8a32000a036c5170005018628a800280bf140c001405584ba2b0a024c22704c22e7a01cc00307ea134a018c473000500ae031800c805310ec07b40279af6000a003c0cd0007009c13381ad000e000a00bc5af0062169a009c013018e3382001c003004e099c06781a1021d000629d853d0c220c742e080011f0d004e06380251741000e013826700060b1a003c02702b9000e0138267012a001c10d802704ce000c1d480ab06dd001e1d480ab004e099c00185ff074a03a423e8017000e02fc0aa80a7005600a40138267002603ea015c0db1371001e0148295000600ac00183a50bfe1b3433b8173004e099c23e801701d2001c05f80a70072012402a81090ae2022c1378077037e27443e185be80ab009c133847d0b4206ac2ad81a28093009c0d08e57107215640d5403981f6186c0f190be80570e942ff86cd0cee009c1338017090600a414a80e9000e0ea415682930532029c0a980fb01e6056430d808b03ae287c06f811900aa127c0cc81f10e61000e07a8003066e093a001c5fd000e009c133847d002e00ac0a984ff01ea00a4001860f11b60b4c32385c1058a0b540968483017203ac25484ab20a6372c71580928057001c07a83a90532012412780a9029100a60158027804e427406e8105029a009c3078dc500c202341d9877d0e4a00e2013c027013e1b4c014404f99a60b7467f4029804e013c14d85e5020a071c7f9402781ba027c1d486e115b605e4350809f020a009c1a583a9020a05341d9877b0ed61df40cb81490052047c064811104e63cfc0b540538ab60902022c48b097d010e25d801582f60a74097806d002a011c048401580de01b40978047002a010402281870142010c0d8817b00a6189c36d8287026e017a037c06d025e011c00a8041008a028402181b100de05ec28d83b50a06430c34180870b5a1544143805e810f021c10a821f028d021e2f480ed045e039a025c087022e012a03ec10b037501b600a817b00fa367c06a840116c2429c042806c81ab01f4245801d002a367c24484eb008601bc013817b01aa021402981e708be1f3404790b70065059e684869919b5035602183e1012101f60bd889d01aa01f40b1c18f031a00720a3c5e901da24bc0318d2f0d323572076cd610412357a06ac04307c2340c0f78cea80fb00540bd84c1097e227402185171d0a0f84222801d02fa061c0194043802a05ec0768483113a010c00e818f088a0292021c0150a0205ec241815100860622037c1af0029017e02c805f00de07bc0e28be080df17a46748697199d017e67381ef19f5005602f8015035a017c0e080d5028e061c133804f029203640e38bdd17a60b6c16f807d161e2fa202fc06f02ce017c0b1416780de05d20b1c2670112096424081e4828f09ec097c17b1696070c01940538b5e00c402940838106089c0128d4e80a7049402985a6811f0214313812f011d04ce69082051a3504962d780310b61048e7b881a2824304845bf822716310486129820916350036006825f128100361338133001a1dcc4aa400d8266051c49683a103e6255c17f81211212048c48e83c312220d04092800d12a104ce0908909126a0cdc1cb8951024a04cc4ab412586d604844848fe50efa0e3c13390370249051e090890904be25041c782670cbe255c0b1894f09961c9c4a881471269058e13381211212097c4a0838f0cbe255c368800912a2240c126415b98ee12d46ac413384ce1b442fc8934824b200c4a741218352099a08fc15b00c2093a048c09103de098467c409199c608246724061834e02aa01ccdbb0091005e01c8091002e01840e481331cb9005e092811f0d42025484e847d012202ac7738f1b02421c0400b412180c200e40488121212e04ce307812c824b047c04a8061213a0764048803901560a54149836f206e06f2090c11f0d42) (ReplayFast.packedGroup 6 0xc002403d830e30d404f808d03de10b40c38003000a061461440018346061c0008c330d3230ea000cde90002333c66a87870b261e343cf81b88003086c0d184370006028c158869919ca342c071833f0b0a342468686390d8237ac01e82371e1e1584176836500023cf201ec495007a00bc1e4854f064609fc3c78c6480d71a148658f1b0c821d040f4401f824a007c362404b8af6005a019c08b009611d4063806b133a01f4035804b08ea025406d80c701aa00cc02c82bb0996297a035c06b00fb012c04a80db0066023403bc4cb158501ae019806b06da00d2035c04b012a036c06a808b132a04b438587eb0df6379c4ba4035871e035c01a4033806601a60468067813e001202ec0a902a60aa2029c2871e1a084a025c03301b90126725805c806700cc024804b11de37f404a808b013e0f8406a848f0d0e03a436180b8809b000c0d14033810e012400180328097021c00c404988ea000c59180490b3e11d400c808b013e109c1f38011001e027406a81028093000c2774045890a18e4084403f91de1124679403b88921272012c0a51bf9007e2bb8016803b012467280251749000e00e800b030a027c0208f5d00a601143a48003007600fc25f848909da0814261801f054a0d1c190825b1d5e1a6434b8d54803f1a6465e40038016061c00184af030e0614005809f003a01047ae8205007e00ec025804d008a130c04684310e92045c05886991982316c00f856d0d7e332200fc12b00d2007c5a387970f321ea41328337067221040a186e6809b1a64618404b830a027c00e800b0082130c34082a4803f01a400f403b830a027c00e800b008201140258749016200fc25f84ed1eba081426183cd030e12bc02681331966311463881fd054a04ac0348c9505fe3a2c0da803b104d01360c2809f003a002c020804500961d2401f84bf091213b42618f5d009a32bc15283470642096c75786931a4501360c2809f003a002c020804b086200fc7ae8187095e15a402682a505fe204c3498d2d18e6311c5a380691d01013634988131969012e01f800b030a027c00e80411eba081400a82a5195e090c659403f830a027c00e800b00823d74102804d00ce00fc11c824301e634da01fc067009a15d40358185013e007400580411eba061c257843104ee013c3cc87a904ca01dc257857500d609dc3cd87c9086207b41028693102609047988d3b1a56012c29f803e80ef08146228497102634d2033c04d0aea01ac0c2809f003a002c0208f5d040a061c257805304ee1e6439086970d32019c1818e8b10263142033c0411eba08144098c7880a7002c0c38002809b01340058185013e00740208f5d040a1a6434b88131aa901360c2809f003a002c0208f5d079a04cc34988131a4501060238073085202ba01fc617050100e603087a4803f04ac73082768017002c667808d030e00740a38039002a12bc12e80668017027c00f8073003a00e40578041002a12b4868818704c2002c026803f00de314c01c801f013e061c00e90d1002a12b403980af0082002c026803f028e007400a806f013e014a033c11906820cdc4e34053892a12b4868822f13a900fe13081ef028e013c643803f189d0136005803903de027c00f8073003a02bc0208015095a43440c38147030a01340278c87007e30ac6178303043a271201fc1ef092a0b6c01f8bdb055e330a01fc21d13a9002e01c81ef013e007c039801d015e010400a84ad21a2061c0c2800b009a013c6438cb117da310c6378d29036a153c033800d092a09ac01f81cf01860312026c0870b5d002e01c826103de061c25780f3001500e61fa801f803e013401c400b9a6e31240058d1e80a3036409f8a8d17ca2f843098be6809b007c21a8185098612fc272807709d61afc85e401f830a12fc272801d017a16bc04a80ec803b028400e8187015a03e40438187028e00540c2811b0112007c12e8aa8803f081c0378187028e023412e8ac3066e34da00ec187015a028407c8015030a022c0468053003e0074048401f828e0154346804d1a3a007c08d80fb00a1014e0c380ad014203e40a38059002a022c046809f00c603ec02a81ef04121a34029805184ba0142029c04f028e00742f680d917e20974098405195f6197c543404d867a08d200fc2611a4d0076026801907be0144009857b009a16b400a804f003a22c47bf82551b990076009857b009a16b41c4801500a2027c02981d7002e100400f801d088a025c0c485ab011e01f4742408f81ee231404740978802007c25c84f100fb01b40934053847e373410180d90f720e1a028c0130af601342d6801701f60e2400c823d0142025c053801f003a11140c3818505f237943338fab0c75013602681871f2901362aa8032802701347ca8053009a00640638051098612f40c284890cce0be403e873f002501f625e84891d2605a2028c0c70af204942d480ad00a210e2029c04d0032013c07d809500ee041427384bd1bca1b7c35885f080a33794867404d8032053c0c38181022e0254468811a8033033c04a8483009a061c0a8805300e2048c0d180510c3e00640df4053817601360678483009e02fc085855f009a0f640298f191d8a3d7409e861a80a7120c02683f502010136241810b017e027c054804f00e2000c0888101024201346798f2708a601f2027c09f001a))) (q (q (ReplayFast.packedGroup 6 0x3a8c02a802a801f214c018836b071e39b406f8b7b00a23a8c306846108be3b8c1fc8445006a132c0078afa80a3214c028836b006a295a004c05f0126009c0044033806601c2031c0330235005e019801680b300cc031805880d7027c108406580660492030cc3700b101766b9805880af044c02c4055813e123a00dc09f00350146828805880972e4402c40498066027c5984047813e37c2022c0c900b101060708058807f027c06c403d822a016201dc0330bbd00e60198a3a805f329438384dd033a2672016c1590009003e054800e805700c441e4021890a0172005c08d0015003604f80e50019007e5958005030a01845c28227048e2ff40178bf4803b027c00680d917d6032403f4011813e00c400680d9183639b406f80eb1d4618345bd8ec108c23b8c1fc800f1b762bea007c1bf0196042a005c001018e0004018800b001300cc0498009003e000c03d801c8017027c293808b130e143404f852708ca027c006800101d628fc07083951a4a03940558a9b00ee00040458987180e1ccc3b7815f1b0e29ca000c0110062027c0068acb09fe0de4016800f001612ac3238d850fd21cac0ca80c10152129c2758487005600440198089172228040d180ad0e92272c16b85930001002e04f800b0a4e00b40078491006602240068acb172228041bc84ff0116261c2868021153623b41c9803b14e6026c01e89ca8043027c0058527001e02a401c808b130e143400883d700562b2c0068033011200844e5859300022dec10781f5090a18340f889ef147d000604f880b000233e40868be2807300c4008400b8022002c007402b805a0044007802b003210bc0a3402b813e00e454d802d001e12440198089001a2b2c5c88a0106f213fc293802b0116261c47683930a1a29cc04d803d83a2235a015c0391536272c015803b813e0ce433a800f015200cc044800d15962e4450088ed02ca301c6c48a730e621ccc15b838103e21dbc276887b10ae28fa01cc09f005a003c019808b07422d2c4c3889f0a4e14340108e09023a16a2016c00f159604ec0a9906d0ca229ca010c09f0116261c0088033011200345658b9114020f0c056802114e628fc6d183950491004604f800f00660224009812500963b140084013840e027c054824d0a4e000c00c8483000e01bc2248b8109e1003e02a809f001a2b2c27f837915863d243f4872b032a030432b8a731f0a04ec019808917222804007814100262a6c1d083c31141004e04f800f0116261c5658ac31e921f7c6bc865714e6301c293803107ea004a007c09f0116261c0198089001a2b2c5c88a011586195c53983811e921f7c6bc8f850276003c7be8a9b180e149c001802580623692007c09f006600b40068acb09fe0de45618f490fd21cac0ca80c101122e44500865714e60a1c0ee8dc31a15002e0188018800b027c0078005001600461268526801f00140078187020a043a007c00508ca0122002c005024e003c0088d5d04a62f2a008c22704122f22007c0cf1bf900160028c6d001e01e401280830072004401f8df30fda00ec116803d044e2e545e681cd171500f66b08c9d039a314a012cb21044e2e02008c0390be5003e0028083013e31b400784b50a4e39a44778686801f2f3c1138d62800b00141f480fd013e31b425985271eba40040f34005810e027c007811b011a0014092815a801f00f400784491bf2113c04f80d3004a4004610800d013e00440838fd517e500965908025177500f66e58128806f02a483b402f8af6015a015c08b130d000601580ad000100ae04f808d000609340024001808e027c019802f0002028c015402f8066022404f8041007a011c0c2808d013e000c0028065030e02cc03e86170c2a00bc2598c6918ce15fc2ad85b500460114120402f8d7e33c2000c04708ca00f401b8001005d00de01e809f015e01cc05e402f808e119401e8187005e333c66a8c330a821e1c6858dbd19be1f1c35f819f0502159c66c402f807a011c232843707ee02641588003030e00bc02884ab00a600dc256808f018e01aa029c033011100de028804708ca00f468580371db23bfc2ae860d02ad00de0c2818702963df41a681570d7e00da028c0031e1e158417482ed046e3cf404786390c7e0d644a4402f807a011c232843707ee000c04880511bd600bc0c382f9062e26f2028c0750122061404f804708ca00f40a580510eda02d406c8445016e117c299828500a615640c14051830e061403a814b1dda024401e809702ce027c0238465030e00cc06385e91732033414386bf00a205140f54075812200f40238465086e023404f8003000a06140c38033095a3b6418d809518361d247b48139020a025c0b386bf1cfe055c03a4097807a038a04ac09f0eda375c0774091807a342a047c18506560c1c4e24047807a37a4018804680fb33bc2598c648093011c04f808d086210a40c2800301a20012023c03d1bd201240c38047021e0f8424d803d00a7038c0b34049813e02340018005007a02f4196818500de0dd201ec09f011a01f401e84af1bbe00cc0c2812500c900f62578ddf086a00f40c280d0807b10cc2578ddf030a023c219803d092a10d40518099015a12bc6ef818700660194048808b1dae154425580b30d7e027c0248e5b0516014c09a409180ca15e401985a8811f33842598c5e80fb) (ReplayFast.packedGroup 4 0x2e02f8093004e0932004c0011339001e004804300020dac002838b066e3ffc3be899d206e039c4ca400580022602001c00300320012001c001011609744ca40018006001c0468059032e00041c7836b108635e400e809307621df43c0818b0e4a1c540228191005e19ac01e4001801a016401f800b01260002005c01f17f5001e0018031018e002c0468031003200041c780530316012c003400b811a21e4035850d00161244000838f00c2210c6bc805303163c14025877d14ae1c94008400b80d6023443c8001071e00d403f800795f613f402e4005849a01a2001c00b0006017c04980270006024c4298005001201a2002c38f005a38ea001c00f000609340354003801e000c6e78ea30c1a0e94029800501be3742002c06500b23c141038781004a1c5402b808100de01b40038b7f096d000e00788530006004c00d8159002a01040298207000a0094042806501e2005a012c0590092308a00ac38f0029006e1c781990082005652b80d7149d004e1b5838f0752120c0198019003605640cc804114ae039c3be801500263ffc01c401b9eba113401b804710ed000e1c7819701be015400d819902b2000c7ae805b0802058a001c05507c2018c026844f000600a2007c1970062003c03583f500060064027802501ea236430885550dbe)) (q (ReplayFast.packedGroup 2 0x183475183a503963c6c7738dd120e60014346803b0c9a03fc19b81db0ec63aea001c001011a001c029800d0006019c0058009062225ec025807f09fe0dac13c89750762365c82480d702c21df42e08647132a04ec3928611004212ac4e8870707ae03040ff802302da1b342c2845a801b023403380310499) (ReplayFast.packedGroup 1 0x1160004046898700020234003806700a6002c00484ff00960c4403f897b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28527 : (runProg 6 (evenMask 217) (s28527,get4 s28527 0) p28527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h44 h60 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4013 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R (R Z5455 u38 38) u102 102),Z967,Z967⟩,⟨(R u103 Z1809 103),(R (R Z7056 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2823 103)⟩,⟨⟨Z141,Z4427,Z141,Z141⟩,⟨Z1140,Z5612,Z1140,Z1140⟩,⟨(R Z2082 u102 102),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u103 Z346 103),Z4704,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1362,(R (R Z5805 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u109 Z2356 109),(R (R Z7665 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5249 u38 38) u102 102),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1531 93),(R Z6670 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2613 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z993,Z5490,Z993,Z993⟩,⟨Z1837,(R Z7136 u64 64),Z1837,Z1837⟩,Z2871⟩,⟨⟨(R u76 Z181 76),Z4495,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1173 u24 24),(R (R Z5663 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2180,(R (R Z7569 u24 24) u88 88),Z2180,Z2180⟩,Z3158⟩,⟨⟨Z392,Z4811,Z392,Z392⟩,⟨Z1404,(R Z6026 u64 64),Z1404,Z1404⟩,⟨(R u113 Z2506 113),(R Z7699 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3427⟩,⟨⟨(R u80 Z755 80),Z5293,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6820 u24 24) u88 88),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2667,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4269,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5535,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R (R Z7237 u24 24) u64 64) u88 88),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u113 Z2934 113)⟩,⟨⟨Z247,(R (R Z4556 u38 38) u102 102),Z247,Z247⟩,⟨(R u93 Z1281 93),Z5715,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7606,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u14 Z476 14),(R (R Z4850 u38 38) u102 102),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u60 Z1431 60),(R (R Z6402 u24 24) u88 88),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u49 Z2525 49),Z7733,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5347,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6855 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2734,Z3765⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4354,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5572,Z1091,Z1091⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z7334 u24 24) u88 88),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2990⟩,⟨⟨Z308,(R (R Z4614 u38 38) u102 102),Z308,Z308⟩,⟨Z1327,(R (R Z5756 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u45 Z2304 45),(R (R Z7643 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3316 u124 124)⟩,⟨⟨Z529,Z4896,Z529,Z529⟩,⟨(R u93 Z1496 93),(R Z6494 u92 92),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2557 113),(R Z7841 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨Z929,Z5401,Z929,Z929⟩,⟨(R Z1760 u102 102),(R (R Z6974 u24 24) u88 88),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2782,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4021,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5464 u38 38) u102 102),Z971,Z971⟩,⟨Z1821,(R Z7106 u64 64),Z1821,Z1821⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨(R Z162 u12 12),(R (R Z4436 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1145 u88 88),(R (R Z5619 u38 38) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z357,(R (R Z4775 u38 38) u102 102),Z357,Z357⟩,⟨Z1374,Z5838,Z1374,Z1374⟩,⟨(R u45 Z2383 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3359⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5261,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1553,(R (R Z6752 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2617 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4220 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,Z5499,Z1003,Z1003⟩,⟨Z1848,(R (R Z7176 u24 24) u88 88),Z1848,Z1848⟩,Z2878⟩,⟨⟨(R u76 Z185 76),Z4508,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1193,(R (R Z5673 u38 38) u102 102),Z1193,Z1193⟩,⟨(R Z2185 u108 108),(R (R Z7575 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3183⟩,⟨⟨Z406,Z4824,Z406,Z406⟩,⟨(R Z1409 u92 92),(R Z6058 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2510 113),(R Z7707 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5303,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1606,(R (R Z6826 u24 24) u88 88),Z1606,Z1606⟩,(R Z2676 u124 124),Z3729⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4298,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5544,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2004 103),(R (R Z7247 u64 64) u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u14 Z261 14),(R (R Z4593 u38 38) u102 102),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1293 93),(R (R Z5721 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2244 44),Z7619,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z488 76),Z4862,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2529 49),Z7745,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3503⟩,⟨⟨Z904,Z5358,Z904,Z904⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6862 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2745,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4381,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1105,Z5579,Z1105,Z1105⟩,⟨Z2048,(R (R Z7339 u24 24) u88 88),Z2048,Z2048⟩,(R Z2994 u124 124)⟩,⟨⟨Z329,Z4650,Z329,Z329⟩,⟨Z1342,Z5769,Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R (R Z7649 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R Z536 u12 12),Z5203,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1502 29),(R Z6523 u92 92),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z3566⟩,⟨⟨Z933,(R (R Z5422 u38 38) u102 102),Z933,Z933⟩,⟨Z1765,(R (R Z6979 u24 24) u88 88),Z1765,Z1765⟩,(R Z2786 u102 102),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4032,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z983,Z5471,Z983,Z983⟩,⟨(R u44 Z1827 44),(R (R Z7112 u24 24) u88 88),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2841⟩,⟨⟨(R Z166 u12 12),Z4454,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1160,Z5633,Z1160,Z1160⟩,⟨Z2136,(R (R Z7510 u24 24) u88 88),Z2136,Z2136⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4790 u38 38) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1383,Z5848,Z1383,Z1383⟩,⟨(R u44 Z2446 44),(R (R Z7679 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3385⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5273,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z6770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u60 Z2645 60),Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4234,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1011 u24 24),Z5516,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1857,Z7221,Z1857,Z1857⟩,(R Z2889 u88 88)⟩,⟨⟨Z194,Z4527,Z194,Z194⟩,⟨(R Z1198 u88 88),Z5688,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2197 44),(R Z7580 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3198⟩,⟨⟨(R u65 Z441 65),Z4833,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1415,(R Z6126 u92 92),Z1415,Z1415⟩,⟨(R u113 Z2514 113),(R Z7718 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5320,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6836 u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R Z2680 u124 124),Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),(R (R Z5553 u38 38) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2013 103),Z7280,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u60 Z2959 60)⟩,⟨⟨Z285,(R (R Z4599 u38 38) u102 102),Z285,Z285⟩,⟨Z1309,Z5734,Z1309,Z1309⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u76 Z500 76),(R (R Z4870 u38 38) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),(R (R Z6462 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2549 113),Z7770,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3524⟩,⟨⟨Z920,Z5376,Z920,Z920⟩,⟨(R Z1735 u38 38),(R (R Z6889 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2762,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4402,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),Z5598,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z7347 u92 92),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z2999⟩,⟨⟨(R u103 Z335 103),Z4666,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1353,Z5781,Z1353,Z1353⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7656 u24 24) u88 88),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3327⟩,⟨⟨(R u76 Z543 76),Z5216,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6538,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 Z2589 49),Z3589⟩,⟨⟨Z942,Z5427,Z942,Z942⟩,⟨Z1789,Z6995,Z1789,Z1789⟩,(R u127 Z2815 127),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4190,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,(R (R Z5477 u38 38) u102 102),Z988,Z988⟩,⟨(R u44 Z1833 44),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u76 Z176 76),Z4476,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1169 u24 24),Z5653,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,(R (R Z7521 u64 64) u92 92),Z2156,Z2156⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨(R u80 Z381 80),Z4799,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1400,Z5998,Z1400,Z1400⟩,⟨(R u80 Z2481 80),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3412⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5280 u38 38) u102 102),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z6809,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2660,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4248,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,Z5527,Z1019,Z1019⟩,⟨(R Z1866 u108 108),(R (R Z7230 u24 24) u88 88),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z227 65),Z4547,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),(R (R Z5708 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,Z7589,Z2230,Z2230⟩,(R Z3207 u125 125)⟩,⟨⟨Z455,Z4843,Z455,Z455⟩,⟨(R u60 Z1422 60),(R Z6190 u92 92),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2518 113),(R Z7723 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5333,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1648 80),Z6842,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u113 Z2714 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4335 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),Z7323,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2978⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4603 u38 38) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1317,Z5743,Z1317,Z1317⟩,⟨(R u60 (R u44 Z2259 44) 60),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,(R u127 Z3300 127)⟩,⟨⟨Z512,Z4883,Z512,Z512⟩,⟨(R u93 Z1490 93),(R (R Z6482 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),(R Z7796 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3531⟩,⟨⟨Z924,(R (R Z5386 u38 38) u102 102),Z924,Z924⟩,⟨Z1753,(R (R Z6959 u24 24) u88 88),Z1753,Z1753⟩,Z2773,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4416,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,Z5603,Z1128,Z1128⟩,⟨(R u103 Z2064 103),Z7385,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u103 Z342 103),Z4680,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1357 u92 92),(R (R Z5798 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7661 u24 24) u88 88),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3337⟩,⟨⟨(R u76 Z547 76),Z5230,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6578,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2603 113),Z3613⟩,⟨⟨Z954,Z5438,Z954,Z954⟩,⟨(R u103 Z1798 103),Z7014,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2819 103),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4014 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z968,Z5457,Z968,Z968⟩,⟨Z1815,(R Z7067 u64 64),Z1815,Z1815⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z147,Z4429,Z147,Z147⟩,⟨(R Z1142 u88 88),Z5613,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7502 u24 24) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3045⟩,⟨⟨Z347,Z4714,Z347,Z347⟩,⟨Z1368,(R (R Z5807 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u109 Z2358 109),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3353⟩,⟨⟨(R u76 Z593 76),Z5252,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1533 93),(R (R Z6719 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2614 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4210,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z997,Z5492,Z997,Z997⟩,⟨(R u44 Z1838 44),Z7146,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2872⟩,⟨⟨(R u76 Z182 76),Z4498,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1186,Z5667,Z1186,Z1186⟩,⟨Z2182,(R (R Z7570 u24 24) u88 88),Z2182,Z2182⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z394 80),(R (R Z4817 u38 38) u102 102),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1406,Z6046,Z1406,Z1406⟩,⟨(R u113 Z2507 113),(R Z7702 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨(R Z776 u111 111),Z5296,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1593 93),(R (R Z6821 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2670,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4278 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5536,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7240 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u14 Z249 14),Z4563,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1286 93),(R (R Z5718 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7607,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u14 Z477 14),Z4852,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1468 29),(R Z6406 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2526 49),Z7735,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5350,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6857,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2736,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4362,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,Z5573,Z1095,Z1095⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z7335 u24 24) u88 88),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2991⟩,⟨⟨Z314,(R (R Z4615 u38 38) u102 102),Z314,Z314⟩,⟨Z1329,(R (R Z5757 u38 38) u102 102),Z1329,Z1329⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7644 u24 24) u88 88),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3317⟩,⟨⟨Z530,Z5196,Z530,Z530⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6498 u92 92),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2558 113),(R Z7842 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3542⟩,⟨⟨Z930,Z5403,Z930,Z930⟩,⟨(R Z1761 u102 102),(R (R Z6976 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2783 u102 102),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z5466,Z979,Z979⟩,⟨Z1822,(R (R (R Z7107 u24 24) u88 88) u92 92),Z1822,Z1822⟩,(R u127 Z2831 127)⟩,⟨⟨(R Z163 u12 12),Z4442,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1146,(R (R Z5620 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u109 Z2122 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u60 Z3056 60)⟩,⟨⟨Z360,Z4777,Z360,Z360⟩,⟨Z1380,Z5839,Z1380,Z1380⟩,⟨(R u45 Z2386 45),(R (R Z7676 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3372⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5262,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z6763 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2626,Z3633⟩⟩,⟨⟨⟨Z35,Z4226,Z35,Z35⟩,⟨Z1004,Z5501,Z1004,Z1004⟩,⟨Z1850,Z7180,Z1850,Z1850⟩,Z2880⟩,⟨⟨Z186,(R (R Z4518 u38 38) u102 102),Z186,Z186⟩,⟨(R Z1195 u88 88),(R (R Z5674 u38 38) u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2186 u108 108),(R (R Z7576 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3195⟩,⟨⟨(R u1 Z408 1),Z4826,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),(R Z6098 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2511 113),(R Z7708 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩,⟨⟨(R u80 Z812 80),Z5305,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z6828 u24 24) u64 64) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2677,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,Z5546,Z1042,Z1042⟩,⟨(R u103 Z2007 103),(R Z7256 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u14 Z264 14),(R (R Z4595 u38 38) u102 102),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1299 93),(R (R Z5723 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7620,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u76 Z489 76),Z4863,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1477 29),(R (R (R Z6451 u24 24) u88 88) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2530 49),Z7746,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3505⟩,⟨⟨Z906,(R (R Z5364 u38 38) u102 102),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6873 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2747,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4387 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z5588,Z1114,Z1114⟩,⟨Z2049,(R (R Z7341 u24 24) u88 88),Z2049,Z2049⟩,(R Z2995 u124 124)⟩,⟨⟨(R u103 Z330 103),Z4652,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1350,Z5770,Z1350,Z1350⟩,⟨(R u109 Z2322 109),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3321⟩,⟨⟨(R u76 Z539 76),Z5212,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6531 u64 64) u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2579 49),Z3572⟩,⟨⟨Z934,Z5424,Z934,Z934⟩,⟨(R Z1786 u39 39),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2787,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,(R (R Z5474 u38 38) u102 102),Z984,Z984⟩,⟨Z1828,(R (R Z7114 u24 24) u88 88),Z1828,Z1828⟩,Z2843⟩,⟨⟨(R Z167 u12 12),Z4462,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1161,Z5638,Z1161,Z1161⟩,⟨(R u44 Z2150 44),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4792,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1384,Z5855,Z1384,Z1384⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3393⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5275,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6794 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u60 Z2646 60),Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),Z5522,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1860,(R (R (R Z7227 u24 24) u88 88) u92 92),Z1860,Z1860⟩,(R Z2890 u88 88)⟩,⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1199 u88 88),Z5694,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2198 44),(R Z7582 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3199⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1417 60),Z6182,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2515 113),(R Z7719 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5322,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z6838 u64 64) u92 92),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2688 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4322,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1065,(R (R Z5554 u38 38) u102 102),Z1065,Z1065⟩,⟨(R u103 Z2015 103),(R Z7282 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z294 u78 78),(R (R Z4600 u38 38) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1310,Z5736,Z1310,Z1310⟩,⟨(R u44 Z2253 44),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u76 Z501 76),(R (R Z4871 u38 38) u102 102),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),(R (R Z6470 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),(R Z7775 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3525⟩,⟨⟨Z921,Z5380,Z921,Z921⟩,⟨Z1736,(R (R Z6905 u24 24) u88 88),Z1736,Z1736⟩,Z2764,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4403,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R (R Z5599 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2061 103),(R Z7350 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u60 Z3008 60)⟩,⟨⟨(R u103 Z336 103),Z4668,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1354 u92 92),Z5784,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2329,(R (R Z7657 u24 24) u88 88),Z2329,Z2329⟩,Z3328⟩,⟨⟨(R u76 Z544 76),Z5217,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z6546,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2590 49),Z3591⟩,⟨⟨Z943,Z5432,Z943,Z943⟩,⟨(R Z1791 u39 39),(R Z7000 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u103 Z2816 103),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,(R (R Z5479 u38 38) u102 102),Z989,Z989⟩,⟨Z1834,(R Z7118 u92 92),Z1834,Z1834⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u76 Z178 76),Z4490,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1170 u24 24),(R (R Z5654 u38 38) u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2170,Z7554,Z2170,Z2170⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u80 Z384 80),Z4803,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1401,Z6006,Z1401,Z1401⟩,⟨(R (R Z2482 u108 108) u111 111),(R Z7688 u92 92),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3413⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5281 u38 38) u102 102),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z6817 u64 64),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,Z2661,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,Z5528,Z1025,Z1025⟩,⟨(R Z1868 u108 108),(R (R Z7232 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z232 65),Z4548,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1261 29),Z5710,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2235,(R Z7596 u64 64),Z2235,Z2235⟩,(R Z3208 u125 125)⟩,⟨⟨Z459,Z4844,Z459,Z459⟩,⟨Z1424,(R (R Z6246 u24 24) u88 88),Z1424,Z1424⟩,⟨(R u113 Z2519 113),(R Z7724 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5335,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6847 u64 64),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u113 Z2719 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4336 u38 38) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),Z5567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z7326,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2979⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4604 u38 38) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1321,Z5745,Z1321,Z1321⟩,⟨(R u44 (R Z2264 u12 12) 44),(R (R (R Z7640 u24 24) u88 88) u92 92),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3304⟩,⟨⟨Z524,Z4884,Z524,Z524⟩,⟨(R u93 Z1491 93),(R (R Z6486 u24 24) u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2554 113),Z7805,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3533⟩,⟨⟨Z926,(R (R Z5388 u38 38) u102 102),Z926,Z926⟩,⟨Z1754,Z6963,Z1754,Z1754⟩,Z2775,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1131,(R (R Z5608 u38 38) u102 102),Z1131,Z1131⟩,⟨(R u103 Z2065 103),(R (R Z7489 u24 24) u88 88),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3041⟩,⟨⟨Z343,Z4687,Z343,Z343⟩,⟨Z1358,(R (R Z5800 u38 38) u102 102),Z1358,Z1358⟩,⟨(R u45 Z2335 45),(R (R Z7662 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3339⟩,⟨⟨(R u76 Z548 76),(R (R Z5238 u38 38) u102 102),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1527 93),(R Z6598 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2604 113),Z3614⟩,⟨⟨Z958,(R (R Z5445 u38 38) u102 102),Z958,Z958⟩,⟨Z1799,(R Z7015 u64 64),Z1799,Z1799⟩,Z2820,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4015 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,Z5459,Z969,Z969⟩,⟨Z1818,(R (R Z7083 u24 24) u88 88),Z1818,Z1818⟩,(R u127 Z2828 127)⟩,⟨⟨Z148,Z4430,Z148,Z148⟩,⟨(R Z1143 u88 88),Z5615,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z7503 u24 24) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z353,Z4716,Z353,Z353⟩,⟨Z1369,(R (R Z5809 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u109 Z2361 109),(R (R Z7673 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5253,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1535 93),(R Z6730 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2615 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4217 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z998,Z5494,Z998,Z998⟩,⟨Z1845,Z7150,Z1845,Z1845⟩,Z2874⟩,⟨⟨Z183,Z4506,Z183,Z183⟩,⟨Z1190,Z5668,Z1190,Z1190⟩,⟨(R Z2183 u108 108),(R (R Z7572 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z397 80),Z4819,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R Z1407 u92 92),(R (R Z6054 u24 24) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5298,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6823 u24 24) u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2673,Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4294,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),Z5537,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7242 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u14 Z255 14),Z4582,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1287 93),(R (R Z5719 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2241 u111 111),Z7609,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u14 Z478 14),(R (R Z4859 u38 38) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),Z6410,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2527 49),(R Z7740 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3498⟩,⟨⟨Z883,(R (R Z5354 u38 38) u102 102),Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6860,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2738,Z3774⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4364,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z5575,Z1101,Z1101⟩,⟨Z2030,(R (R Z7337 u24 24) u88 88),Z2030,Z2030⟩,Z2992⟩,⟨⟨Z317,(R (R Z4616 u38 38) u102 102),Z317,Z317⟩,⟨Z1330,(R (R Z5759 u38 38) u102 102),Z1330,Z1330⟩,⟨(R u109 Z2314 109),(R (R Z7646 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨Z531,Z5197,Z531,Z531⟩,⟨Z1500,(R Z6502 u92 92),Z1500,Z1500⟩,⟨Z2574,(R Z7852 u64 64),Z2574,Z2574⟩,Z3559⟩,⟨⟨Z931,Z5410,Z931,Z931⟩,⟨Z1762,(R (R Z6977 u24 24) u88 88),Z1762,Z1762⟩,(R Z2784 u102 102),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4028,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,Z5468,Z980,Z980⟩,⟨(R u44 Z1823 44),(R (R Z7109 u24 24) u88 88),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z164,Z4450,Z164,Z164⟩,⟨(R Z1147 u88 88),(R (R Z5621 u38 38) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z366,Z4786,Z366,Z366⟩,⟨Z1381,Z5843,Z1381,Z1381⟩,⟨(R u45 Z2395 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5263,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z6766,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2628,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4228,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z5504,Z1005,Z1005⟩,⟨Z1854,(R (R Z7203 u24 24) u88 88),Z1854,Z1854⟩,Z2883⟩,⟨⟨(R u76 Z187 76),(R (R Z4519 u38 38) u102 102),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1196 u88 88),(R (R Z5675 u38 38) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2188 u108 108),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3196⟩,⟨⟨(R u1 Z420 1),(R (R Z4829 u38 38) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1411 u92 92),Z6118,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2512 113),(R Z7709 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5317,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6831 u92 92),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R Z2678 u124 124),Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z5549,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2009 103),(R Z7264 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z270 u38 38),(R (R Z4596 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1304,Z5732,Z1304,Z1304⟩,⟨(R u44 Z2247 44),(R Z7622 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z495,Z4866,Z495,Z495⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z6454 u24 24) u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2531 49),(R Z7747 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3512⟩,⟨⟨Z907,Z5366,Z907,Z907⟩,⟨Z1712,(R Z6882 u64 64),Z1712,Z1712⟩,Z2749,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4388 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R (R Z5589 u38 38) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2050,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2050,Z2050⟩,(R Z2996 u124 124)⟩,⟨⟨Z332,Z4656,Z332,Z332⟩,⟨Z1351,Z5772,Z1351,Z1351⟩,⟨(R u109 Z2324 109),(R (R Z7652 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3323⟩,⟨⟨(R u76 Z541 76),(R (R Z5213 u38 38) u102 102),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1504 29),Z6534,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2587 49),Z3574⟩,⟨⟨Z936,Z5425,Z936,Z936⟩,⟨(R Z1787 u39 39),(R Z6984 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2791,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,(R (R Z5475 u38 38) u102 102),Z985,Z985⟩,⟨(R u44 Z1829 44),(R (R Z7115 u24 24) u88 88),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2846⟩,⟨⟨(R u76 Z172 76),Z4463,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1164,Z5643,Z1164,Z1164⟩,⟨(R u44 Z2151 44),(R Z7516 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4794,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1385,Z5864,Z1385,Z1385⟩,⟨(R u80 Z2476 80),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3395⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5278 u38 38) u102 102),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),(R Z6805 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u60 Z2648 60),Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4238,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),Z5525,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1863,(R (R Z7228 u24 24) u88 88),Z1863,Z1863⟩,(R Z2891 u88 88)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5698,Z1200,Z1200⟩,⟨(R u44 Z2199 44),(R Z7585 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R Z3205 u125 125)⟩,⟨⟨(R u65 Z447 65),(R (R Z4840 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1418,(R (R Z6186 u24 24) u88 88),Z1418,Z1418⟩,⟨(R u113 Z2516 113),(R Z7720 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5328,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6839,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2708 113),Z3758⟩⟩,⟨⟨⟨Z87,Z4326,Z87,Z87⟩,⟨(R u93 Z1070 93),(R (R Z5555 u38 38) u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),(R (R Z7308 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4601 u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1315,Z5738,Z1315,Z1315⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R u127 Z3298 127)⟩,⟨⟨Z505,(R (R Z4872 u38 38) u102 102),Z505,Z505⟩,⟨(R u93 Z1487 93),(R (R Z6474 u24 24) u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2551 113),Z7784,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3527⟩,⟨⟨Z922,(R (R Z5383 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1737 u38 38),(R (R Z6920 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2769,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4404,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),Z5601,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2062 103),(R Z7361 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u60 Z3009 60)⟩,⟨⟨Z340,Z4676,Z340,Z340⟩,⟨(R Z1355 u92 92),(R (R Z5796 u38 38) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2330 45),(R (R Z7658 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3333⟩,⟨⟨(R u76 Z545 76),(R (R Z5226 u38 38) u102 102),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6566 u64 64),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u49 Z2591 49),Z3594⟩,⟨⟨Z944,(R (R Z5434 u38 38) u102 102),Z944,Z944⟩,⟨(R u103 Z1796 103),(R Z7008 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2817,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z5488,Z991,Z991⟩,⟨(R u44 Z1835 44),(R Z7125 u92 92),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2867⟩,⟨⟨Z179,Z4492,Z179,Z179⟩,⟨(R Z1171 u24 24),Z5656,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2171,(R Z7556 u64 64),Z2171,Z2171⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z386,(R (R Z4804 u38 38) u102 102),Z386,Z386⟩,⟨Z1402,Z6015,Z1402,Z1402⟩,⟨(R u49 Z2490 49),(R Z7689 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3417⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5283 u38 38) u102 102),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2664,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4258,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z5532,Z1031,Z1031⟩,⟨(R Z1869 u108 108),(R (R Z7233 u24 24) u88 88),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4553 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1266 29),Z5711,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2236 u108 108) u111 111),Z7599,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u14 Z465 14),Z4847,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u60 Z1426 60),(R Z6250 u92 92),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2521 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5343 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6848,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2720 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4345,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z7332 u24 24) u88 88) u92 92),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2982⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4605 u38 38) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1322,(R (R Z5754 u38 38) u102 102),Z1322,Z1322⟩,⟨(R u45 Z2297 45),(R (R (R Z7641 u24 24) u88 88) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3305⟩,⟨⟨Z525,Z4885,Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R Z6487 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R Z7807 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3536⟩,⟨⟨Z927,Z5398,Z927,Z927⟩,⟨Z1758,(R (R (R Z6971 u24 24) u88 88) u92 92),Z1758,Z1758⟩,Z2778,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4423,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1138,Z5610,Z1138,Z1138⟩,⟨(R u103 Z2066 103),Z7498,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u127 Z3042 127)⟩,⟨⟨(R u103 Z344 103),Z4688,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1359 u92 92),(R (R Z5802 u38 38) u102 102),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7663 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3341⟩,⟨⟨Z554,Z5242,Z554,Z554⟩,⟨(R u93 Z1528 93),(R Z6599 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2605 113),Z3615⟩,⟨⟨Z959,Z5448,Z959,Z959⟩,⟨Z1800,(R Z7026 u64 64),Z1800,Z1800⟩,(R u127 (R u103 Z2821 103) 127),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4016 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z5462,Z970,Z970⟩,⟨(R u44 Z1820 44),(R (R Z7095 u24 24) u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u103 Z2829 103)⟩,⟨⟨Z160,(R (R Z4434 u38 38) u102 102),Z160,Z160⟩,⟨(R Z1144 u88 88),(R (R Z5618 u38 38) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z7504 u24 24) u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u60 Z3054 60)⟩,⟨⟨Z354,Z4774,Z354,Z354⟩,⟨Z1370,(R (R Z5812 u38 38) u102 102),Z1370,Z1370⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7674 u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5259 u38 38) u102 102),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1552 u78 78),(R (R Z6736 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2616 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4219 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5495,Z999,Z999⟩,⟨Z1847,(R Z7172 u64 64),Z1847,Z1847⟩,Z2877⟩,⟨⟨(R u76 Z184 76),Z4507,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1191,Z5670,Z1191,Z1191⟩,⟨(R Z2184 u108 108),(R (R Z7574 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z402 u88 88),Z4821,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1408 u92 92),(R (R Z6055 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2509 113),(R Z7706 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5299,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6825 u24 24) u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2675 u124 124),Z3726⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4295,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5542 u38 38) u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1917 109),(R Z7245 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2946⟩,⟨⟨(R u14 Z258 14),Z4584,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1292 93),(R (R Z5720 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2243 44),Z7610,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z483 u12 12),Z4861,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),Z6414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2528 49),Z7742,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3500⟩,⟨⟨Z894,Z5356,Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6861,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2743,Z3794⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4378,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1102,Z5577,Z1102,Z1102⟩,⟨Z2047,(R (R Z7338 u24 24) u88 88),Z2047,Z2047⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z323 u39 39),Z4649,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z5768,Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R (R Z7647 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R Z534 u12 12),(R (R Z5199 u38 38) u102 102),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1501 29),(R Z6515 u92 92),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49),Z3564⟩,⟨⟨Z932,Z5419,Z932,Z932⟩,⟨(R Z1763 u102 102),(R (R Z6978 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2785 u102 102),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z981,Z5469,Z981,Z981⟩,⟨(R u44 Z1826 44),(R (R Z7110 u24 24) u88 88),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2840⟩,⟨⟨(R Z165 u12 12),Z4452,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1148,(R (R Z5623 u38 38) u102 102),Z1148,Z1148⟩,⟨Z2133,(R (R Z7509 u24 24) u88 88),Z2133,Z2133⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4787,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1382,Z5845,Z1382,Z1382⟩,⟨Z2435,(R (R Z7678 u24 24) u88 88),Z2435,Z2435⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5268 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z6767 u24 24) u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u60 Z2639 60),Z3637⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1009,(R (R Z5512 u38 38) u102 102),Z1009,Z1009⟩,⟨Z1856,Z7219,Z1856,Z1856⟩,Z2887⟩,⟨⟨Z190,(R (R Z4520 u38 38) u102 102),Z190,Z190⟩,⟨(R Z1197 u88 88),(R (R Z5676 u38 38) u102 102),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2189,(R Z7579 u92 92),Z2189,Z2189⟩,Z3197⟩,⟨⟨(R u65 Z440 65),Z4831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1414,(R (R Z6122 u24 24) u88 88),Z1414,Z1414⟩,⟨(R u113 Z2513 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3460⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5318 u38 38) u102 102),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6834 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R Z2679 u124 124),Z3739⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1056 29),(R (R Z5552 u38 38) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2010 103),Z7266,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u60 Z2958 60)⟩,⟨⟨Z276,(R (R Z4597 u38 38) u102 102),Z276,Z276⟩,⟨Z1307,Z5733,Z1307,Z1307⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u76 Z499 76),(R (R Z4869 u38 38) u102 102),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),(R (R Z6458 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2532 49),(R Z7758 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3521⟩,⟨⟨Z908,Z5368,Z908,Z908⟩,⟨(R Z1734 u38 38),(R Z6883 u64 64),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2757 u38 38),Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4397,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),Z5593,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z7345 u92 92),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u103 Z333 103),Z4659,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1352,Z5777,Z1352,Z1352⟩,⟨(R u109 Z2326 109),(R (R Z7654 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨(R u76 Z542 76),Z5215,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1505 29),Z6535,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2588 49),Z3575⟩,⟨⟨Z941,Z5426,Z941,Z941⟩,⟨(R Z1788 u39 39),(R (R Z6991 u64 64) u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2794,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R (R Z5476 u38 38) u102 102),Z986,Z986⟩,⟨(R u44 Z1832 44),(R (R Z7116 u24 24) u88 88),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2852⟩,⟨⟨(R u76 Z175 76),Z4470,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1167,Z5645,Z1167,Z1167⟩,⟨(R u44 Z2152 44),(R Z7519 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z380,Z4797,Z380,Z380⟩,⟨Z1386,(R (R Z5982 u24 24) u88 88),Z1386,Z1386⟩,⟨(R u80 Z2477 80),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3397⟩,⟨⟨Z724,(R (R Z5279 u38 38) u102 102),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z6806 u24 24) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2651,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4246,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,Z5526,Z1018,Z1018⟩,⟨(R Z1865 u108 108),(R (R Z7229 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u49 Z2913 49)⟩,⟨⟨(R u65 Z226 65),Z4546,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5700,Z1254,Z1254⟩,⟨Z2229,(R (R Z7587 u64 64) u92 92),Z2229,Z2229⟩,(R Z3206 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4842,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1420 60),(R (R Z6187 u24 24) u88 88),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2517 113),(R (R Z7722 u64 64) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5331 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1642 80),Z6840,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2713 113),Z3759⟩⟩,⟨⟨⟨Z88,(R (R Z4334 u38 38) u102 102),Z88,Z88⟩,⟨(R u93 Z1076 93),(R (R Z5557 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),(R (R Z7320 u24 24) u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2965⟩,⟨⟨(R Z296 u102 102),(R (R Z4602 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1316,Z5739,Z1316,Z1316⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R (R Z7638 u24 24) u88 88) u92 92),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z510 u78 78),(R (R Z4874 u38 38) u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z6478 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),(R Z7786 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3528⟩,⟨⟨Z923,(R (R Z5385 u38 38) u102 102),Z923,Z923⟩,⟨Z1752,(R (R Z6947 u24 24) u88 88),Z1752,Z1752⟩,Z2771,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4414,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,Z5602,Z1127,Z1127⟩,⟨(R u103 Z2063 103),(R Z7369 u64 64),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u103 Z341 103),Z4678,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1356 u92 92),(R (R Z5797 u38 38) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3335⟩,⟨⟨(R u76 Z546 76),Z5229,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1509 29),Z6570,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2602 113),Z3596⟩,⟨⟨Z953,Z5437,Z953,Z953⟩,⟨(R u103 Z1797 103),Z7011,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u127 Z2818 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z5489,Z992,Z992⟩,⟨(R u44 Z1836 44),(R (R Z7127 u64 64) u92 92),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2868⟩,⟨⟨Z180,Z4493,Z180,Z180⟩,⟨(R Z1172 u24 24),Z5658,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2179,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2179,Z2179⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u80 Z390 80),Z4806,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1403,Z6019,Z1403,Z1403⟩,⟨(R u49 Z2505 49),(R (R Z7696 u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3424⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5292,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6819 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2666,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4262,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5533 u38 38) u102 102),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1870 u108 108),(R (R Z7235 u24 24) u88 88),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨Z244,(R (R Z4555 u38 38) u102 102),Z244,Z244⟩,⟨Z1278,Z5713,Z1278,Z1278⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7604 u64 64),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u14 Z466 14),Z4849,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u60 Z1428 60),(R (R Z6354 u24 24) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2522,(R (R Z7732 u64 64) u92 92),Z2522,Z2522⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5345,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6850,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2731 u125 125),Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4346,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),Z5570,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7333 u24 24) u88 88),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2989⟩,⟨⟨Z300,(R (R Z4607 u38 38) u102 102),Z300,Z300⟩,⟨Z1323,(R (R Z5755 u38 38) u102 102),Z1323,Z1323⟩,⟨(R u45 Z2300 45),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3310⟩,⟨⟨Z528,Z4887,Z528,Z528⟩,⟨(R u93 Z1494 93),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2556 113),(R Z7816 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3538⟩,⟨⟨Z928,Z5399,Z928,Z928⟩,⟨(R Z1759 u102 102),(R (R Z6973 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2781 u102 102),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4426,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,Z5611,Z1139,Z1139⟩,⟨Z2073,(R Z7500 u64 64),Z2073,Z2073⟩,(R u127 Z3043 127)⟩,⟨⟨(R u103 Z345 103),Z4702,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1360,(R (R Z5803 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7664 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3351⟩,⟨⟨Z564,Z5247,Z564,Z564⟩,⟨(R u93 Z1530 93),Z6606,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2612 113),Z3616⟩,⟨⟨Z960,Z5449,Z960,Z960⟩,⟨(R u103 Z1808 103),(R (R Z7041 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u127 Z2822 127),Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28527 ok28527)
