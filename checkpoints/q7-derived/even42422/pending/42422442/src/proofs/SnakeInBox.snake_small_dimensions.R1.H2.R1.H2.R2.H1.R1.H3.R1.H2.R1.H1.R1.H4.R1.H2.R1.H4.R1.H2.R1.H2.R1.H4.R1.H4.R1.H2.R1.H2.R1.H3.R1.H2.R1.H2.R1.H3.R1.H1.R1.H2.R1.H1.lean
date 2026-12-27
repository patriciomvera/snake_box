import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s28575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 64324987412501) (lf 14228258900) (lf 64324987412501) (lf 64324987412501)) (node (lf 680011) (lf 9298059838636526469184) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 16375513096) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3020005381) (lf 1008900880973791267) (lf 3020005381) (lf 3020005381)) (node (lf 532541) (lf 9298059825442386935848) (lf 532541) (lf 532541)) (node (lf 8929278100447367282850) (lf 9298167931624653324364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153058410315284712) (lf 9076897052742051069988) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1335331) (lf 954868679756505152) (lf 1335331) (lf 1335331)) (node (lf 963880284776317062) (lf 9150548925446248644652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899561) (lf 16844783636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 1153051260133146692) (lf 3514795) (lf 3514795))) (node (node (lf 11342758052) (lf 1144006673993547816) (lf 11342758052) (lf 11342758052)) (node (lf 1513271053890756680) (lf 116560312827956) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735727) (lf 138005219033144) (lf 140203907735727) (lf 140203907735727)) (lf 3522881))) (node (node (node (lf 1335435) (lf 92369916657704) (lf 1335435) (lf 1335435)) (node (lf 31339772796951) (lf 1117024658647875696) (lf 31339772796951) (lf 31339772796951)) (node (lf 1663131) (lf 139650862661696) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 1044949469739221000) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 516143) (lf 9298113868637915480104) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 9150593983432754987092) (lf 16443613413) (lf 16443613413)) (node (lf 1153060609606975724) (lf 15972810808) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101532526851584983048) (lf 8264961095818015064110) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040943819) (lf 138005219033110) (lf 16040943819) (lf 16040943819)) (node (lf 3277079) (lf 1153055660595642472) (lf 3277079) (lf 3277079))) (node (node (lf 24741897609229) (lf 864786795630952494) (lf 24741897609229) (lf 24741897609229)) (node (lf 7718215763) (lf 9298276004821570879540) (lf 7718215763) (lf 7718215763)) (node (lf 1657386792662138960) (lf 936857584546742342) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3244369))) (node (node (node (lf 107763146522757) (lf 131951059927075) (lf 107763146522757) (lf 107763146522757)) (node (lf 135252682399910) (lf 8264925063722461151272) (lf 135252682399910) (lf 135252682399910)) (node (lf 139653010940118) (lf 9298239982621621616704) (lf 139653010940118) (lf 139653010940118)) (node (lf 140204310421719) (lf 17181032462) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1543675923) (lf 1116991674574110772) (lf 1543675923) (lf 1543675923)) (node (lf 175926223011896) (lf 95669054717996) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 9372063014101892137072) (lf 6912794663) (lf 6912794663)) (node (lf 141304359002361) (lf 17181573200) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 56628003266567) (lf 1117009263874179139) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328511995280900106) (lf 136351119769646) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104396091627) (lf 1130534359494672422) (lf 139104396091627) (lf 139104396091627)) (lf 3260711)) (node (node (lf 25841409253391) (lf 1116991673299042356) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832804037) (lf 9150485880549023481910) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011597586640) (lf 1130534363923857512) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3473761))) (node (node (node (lf 1188989884648439812) (lf 11275624488) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516139) (lf 8264961092519480180776) (lf 516139) (lf 516139)) (node (lf 942147) (lf 9298167929425630068808) (lf 942147) (lf 942147)) (node (lf 66528440295481) (lf 140751447654422) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 97926681115943859833552900) (lf 9371765739143089799212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642281) (lf 138005219033096) (lf 66528037642281) (lf 66528037642281)) (node (lf 9482770506747171569856) (lf 140750776483896) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8486322024707295297670) (lf 1135043456478969976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 105565196386356) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 16846258284) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424565)) (node (node (lf 1466419) (lf 1116998270368809024) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 8855401025763917086774) (lf 1761493) (lf 1761493)) (node (lf 68727597867093) (lf 91262015422472) (lf 68727597867093) (lf 68727597867093)) (lf 3244397)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 64324987297813) (lf 16644178040) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 7896125303430559924288) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 114354578456584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95117487743115) (lf 1116987273641295907) (lf 95117487743115) (lf 95117487743115)) (node (lf 8389107765) (lf 8855355982071061905448) (lf 8389107765) (lf 8389107765)) (node (lf 7047258181) (lf 123159530176596) (lf 7047258181) (lf 7047258181)) (node (lf 1007723) (lf 134151559610406) (lf 1007723) (lf 1007723))) (node (node (lf 417827) (lf 1116998268757737507) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 9298167914032467279916) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 138005084798996) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227913) (lf 9076734941847163109446) (lf 3227913) (lf 3227913))) (node (node (lf 15570641062) (lf 864785696119324716) (lf 15570641062) (lf 15570641062)) (node (lf 114912724066449) (lf 136351522422836) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017710) (lf 1130512371275055172) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 98966986424372) (lf 1409359877) (lf 1409359877)) (node (lf 30239992635415) (lf 1144050654458658936) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353237) (lf 9150539929242110165056) (lf 16980353237) (lf 16980353237)) (node (lf 69826975162455) (lf 1108013059601661960) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 96216999387275) (lf 819754099167117364) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953575599) (lf 8855446054063609479208) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 9372081013107238862932) (lf 16443547813) (lf 16443547813)) (node (lf 2089087) (lf 108864805060676) (lf 2089087) (lf 2089087))) (node (node (lf 99517145063557) (lf 1144026466477916236) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512069) (lf 105564793733166) (lf 13490512069) (lf 13490512069)) (node (lf 62129722712141) (lf 16845668388) (lf 62129722712141) (lf 62129722712141)) (lf 3473693)) (node (node (lf 11068316684945203691532) (lf 954858788178526254) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 16309215443) (lf 7527136373262611120182) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107217) (lf 1130537660177088582) (lf 132507192107217) (lf 132507192107217)) (lf 3539285))) (node (node (node (lf 2617319431) (lf 138549405024380) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136309) (lf 7527082322370501181480) (lf 66524279136309) (lf 66524279136309)) (node (lf 23623114846) (lf 9372081002112122585152) (lf 23623114846) (lf 23623114846)) (node (lf 140204310323383) (lf 936856480001851412) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3556941843) (lf 1144013269854871604) (lf 3556941843) (lf 3556941843)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 15638257831) (lf 16844505096) (lf 15638257831) (lf 15638257831)) (node (lf 141304358969537) (lf 17181769832) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 96218610196615) (lf 1117010366271782998) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679437) (lf 8855446057362144362542) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 1269816) (lf 139104127639725) (lf 139104127639725)) (lf 3162411)) (node (node (lf 11142328850567594852390) (lf 900819990696493110) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426781003799) (lf 8265060179407863906358) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896691) (lf 140754334580840) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 1188989886728839172) (lf 1080956280485314600) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1564843) (lf 9371765736944066543656) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 9372026963314640552008) (lf 1990885) (lf 1990885)) (node (lf 1693419988264484920) (lf 11006312484) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 19059408908) (lf 1116992774085738550) (lf 19059408908) (lf 19059408908)) (node (lf 8412670172896167502018) (lf 8265006130714777223212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205487820840) (lf 738675560435449868) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162371) (lf 140753326932024) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 774711504548495400) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707800064226900869260) (lf 8855301945472603127860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 16846323828) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424567)) (node (node (lf 7717969971) (lf 13422952520) (lf 7717969971) (lf 7717969971)) (node (lf 2040023) (lf 9150593966940080570422) (lf 2040023) (lf 2040023)) (node (lf 68727329300533) (lf 108856348950536) (lf 68727329300533) (lf 68727329300533)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593222676) (lf 1117009265485086804) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827027) (lf 9298077853035035983936) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618382004) (lf 936856480001851400) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 112709673787525) (lf 1144008871808172067) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564735) (lf 116559507521576) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 136354475212896) (lf 7315693605) (lf 7315693605)) (node (lf 2056427) (lf 7674728331454972461094) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1144019866924613667) (lf 1466531) (lf 1466531)) (node (lf 57729796874311) (lf 9298276000423524368428) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855486620552901755048) (lf 2056214) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178765) (lf 1153051260267364422) (lf 3178765) (lf 3178765))) (node (node (lf 7181033515) (lf 954857688666898476) (lf 7181033515) (lf 7181033515)) (node (lf 132505178546321) (lf 8265105214304626065460) (lf 132505178546321) (lf 132505178546321)) (node (lf 1144045712696983726) (lf 1130531062973005892) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 105564056191040) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855654) (lf 7084324435803647606824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510338135) (lf 8855401031261475225664) (lf 6510338135) (lf 6510338135)) (node (lf 113038991888536552793096246) (lf 140753998102536) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 95667176464522) (lf 900818886352986164) (lf 95667176464522) (lf 95667176464522)) (node (lf 17114325167) (lf 9150666016837537234984) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 9371954913417183887446) (lf 7986815079) (lf 7986815079)) (node (lf 115457101795695841518534718) (lf 17181474884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692565637) (lf 15033983072) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012103) (lf 9298023799943902789678) (lf 15638012103) (lf 15638012103)) (node (lf 62129722662989) (lf 11141341222) (lf 62129722662989) (lf 62129722662989)) (lf 3408159)) (node (node (lf 130303739125925) (lf 1135002773273673774) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 140754334302278) (lf 141303419347177) (lf 141303419347177)) (lf 3539287))) (node (node (node (lf 2617434119) (lf 774711505823563816) (lf 2617434119) (lf 2617434119)) (node (lf 35737953542185) (lf 9297969753449839362088) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843421) (lf 9371864833728054919240) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 891803990382395414) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5704687637) (lf 900827140072210486) (lf 5704687637) (lf 5704687637)) (node (lf 1630403) (lf 9150395803058917769260) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 8254849032) (lf 16577781959) (lf 16577781959)) (node (lf 141304224751809) (lf 134156391448686) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127004935774343) (lf 1117015860944044067) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 100067638165556) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 16845930564) (lf 132507057823917) (lf 132507057823917)) (lf 3359023)) (node (node (lf 131404458746023) (lf 1008906381753581622) (lf 131404458746023) (lf 131404458746023)) (node (lf 12618104422856248672278) (lf 136351656640566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643)) (lf 3342691))) (node (node (node (lf 5033287691) (lf 783720904101576748) (lf 5033287691) (lf 5033287691)) (node (lf 1466523) (lf 9371810772940340330536) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 123158993305676) (lf 1990887) (lf 1990887)) (node (lf 16712130805) (lf 127554355527716) (lf 16712130805) (lf 16712130805))) (node (node (lf 157236471185422) (lf 1144014371850010678) (lf 157236471185422) (lf 157236471185422)) (node (lf 8412670172895966150788) (lf 9371810775139363586092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205353373736) (lf 1130531059214909452) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227907) (lf 8560181070686570725444) (lf 3227907) (lf 3227907))) (node (node (lf 31338833158153) (lf 918826692624613416) (lf 31338833158153) (lf 31338833158153)) (node (lf 1712209) (lf 7527172400960118521908) (lf 1712209) (lf 1712209)) (node (lf 62129856897071) (lf 2097403) (lf 62129856897071) (lf 62129856897071)) (lf 3506491)) (node (node (lf 16308936883) (lf 1135017066924834888) (lf 16308936883) (lf 16308936883)) (node (lf 1745097) (lf 9298276005921082507318) (lf 1745097) (lf 1745097)) (node (lf 139104933028083) (lf 11140382728) (lf 139104933028083) (lf 139104933028083)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 16376045746) (lf 1080981567977685078) (lf 16376045746) (lf 16376045746)) (node (lf 1728715) (lf 123158187999296) (lf 1728715) (lf 1728715)) (node (lf 69827109511283) (lf 936857579513495560) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 918813498284261508) (lf 819750800632234030) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8523358271) (lf 138549740404776) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 138555109113976) (lf 15906709733) (lf 15906709733)) (node (lf 1711436586065690684) (lf 13288128568) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 55528894308389) (lf 963880284506996808) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 8264952088618760306734) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 138004547862550) (lf 7449976939) (lf 7449976939)) (node (lf 3195157) (lf 1153049061915164752) (lf 3195157) (lf 3195157))) (node (node (lf 15772000427) (lf 1135001673762045996) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069898653840) (lf 9298167918430513791028) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856913489) (lf 1130538759554515012) (lf 62129856913489) (lf 62129856913489)) (lf 3244363))) (node (node (node (lf 4630814725) (lf 1335440) (lf 4630814725) (lf 4630814725)) (node (lf 104465887019174) (lf 9297933724652820332584) (lf 104465887019174) (lf 104465887019174)) (node (lf 778327) (lf 9150593972437638709312) (lf 778327) (lf 778327)) (node (lf 140204444672215) (lf 1153011673955860492) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114908697059469) (lf 963869282075697204) (lf 114908697059469) (lf 114908697059469)) (node (lf 1441187619047702584) (lf 9372062974519473537064) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927751) (lf 9298276029010826690656) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099734106302) (lf 17181491270) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526037914533249156) (lf 16912449603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 112161863598126) (lf 15638077641) (lf 15638077641)) (node (lf 62129722466349) (lf 1130512369261789222) (lf 62129722466349) (lf 62129722466349)) (lf 3178789)) (node (node (lf 129753983303820) (lf 918833289694380084) (lf 129753983303820) (lf 129753983303820)) (node (lf 1531287650685304852) (lf 9371810780636921724982) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1153054011731837160) (lf 1130537660848177232) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 900812295390167080) (lf 13355835527) (lf 13355835527)) (node (lf 11511308765289750364200) (lf 7527091329569755938856) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 17248821457) (lf 136352864600136) (lf 17248821457) (lf 17248821457)) (node (lf 9372058511608756486326) (lf 2097174) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3691175943) (lf 954863182198366262) (lf 3691175943) (lf 3691175943)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 138002668584968) (lf 66528037642343) (lf 66528037642343)) (node (lf 141303956250817) (lf 891820483057057848) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6715398561535624495238) (lf 1144037461594194016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 9150404814656219037748) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127590605) (lf 16846028880) (lf 139104127590605) (lf 139104127590605)) (lf 3277107)) (node (node (lf 1071952929991475342) (lf 1144014370574942262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108007568553951430) (lf 8855392018564662329398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306159701) (lf 140754334695542) (lf 66528306159701) (lf 66528306159701)) (lf 3309929))) (node (node (node (lf 7453250302387237781643) (lf 900814494413422636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056347) (lf 7896107275837910876200) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 8265096220299510841420) (lf 1925315) (lf 1925315)) (node (lf 141303956283625) (lf 135250937036836) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1581201) (lf 918839882200645667) (lf 1581201) (lf 1581201)) (node (lf 12027736542807803314182) (lf 138550008840236) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915977) (lf 10403037198) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326211) (lf 9076734940747651481668) (lf 3326211) (lf 3326211))) (node (node (lf 10920724715757726105608) (lf 1008898685172187176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 62128917192777) (lf 112162266251316) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 138001997414456) (lf 140203907735787) (lf 140203907735787)) (lf 3408193)) (node (node (lf 8929043885775664726162) (lf 1080976070419546188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040009) (lf 109964048269376) (lf 2040009) (lf 2040009)) (node (lf 134706483601589) (lf 13153894408) (lf 134706483601589) (lf 134706483601589)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 31339638464533) (lf 14362476630) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007699) (lf 9371846814931498893376) (lf 1007699) (lf 1007699)) (node (lf 136905641074869) (lf 16509747208) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 5167489029) (lf 1008900885470511148) (lf 5167489029) (lf 5167489029)) (node (lf 8389140541) (lf 9371846801737359360040) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 1024123) (lf 11140530214) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 963875879145439267) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 9371909854331165917228) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474212521) (lf 138001863180308) (lf 128108474212521) (lf 128108474212521)) (node (lf 3547567) (lf 1153055658179723332) (lf 3547567) (lf 3547567))) (node (node (lf 127554691580068) (lf 783720902826508332) (lf 127554691580068) (lf 127554691580068)) (node (lf 12396716473473078755400) (lf 117659824472116) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 17180876856) (lf 140203773485231) (lf 140203773485231)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 94567664025635) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772698647) (lf 1135039057157390448) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 7896161332227578953792) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 1098992666072973320) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3154239499) (lf 1116988376039227438) (lf 3154239499) (lf 3154239499)) (node (lf 8523341871) (lf 9371900844932887904296) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 9298167936022699835476) (lf 15906676933) (lf 15906676933)) (node (lf 1153060609606975708) (lf 16375513144) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517413531813) (lf 954875282128011340) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101532530700077023240) (lf 9150404811357684154414) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9224444023324234301610) (lf 747687708499165220) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375389) (lf 1153056760107286632) (lf 3375389) (lf 3375389))) (node (node (lf 59926403964941) (lf 900815592649981998) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 9372062981116543303732) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792527921232) (lf 1130517868967493702) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3391829))) (node (node (node (lf 1105927) (lf 136349106503715) (lf 1105927) (lf 1105927)) (node (lf 1107989974220161190) (lf 6715425583125804515368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 9372026958916594040896) (lf 1843297) (lf 1843297)) (node (lf 140204310421687) (lf 11006148628) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3422724115) (lf 1135006073083625524) (lf 3422724115) (lf 3422724115)) (node (lf 17248559295) (lf 7822203208151649861676) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 9372081032898448162936) (lf 16040927463) (lf 16040927463)) (node (lf 141304359002353) (lf 129757942218856) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88859811084653856798556166) (lf 1135023665269669972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 138550143057966) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1130537658029604902) (lf 132507057873101) (lf 132507057873101)) (lf 3309863)) (node (node (lf 61026049810447) (lf 1135006071808557108) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443416773) (lf 9298059833138968330294) (lf 16443416773) (lf 16443416773)) (node (lf 7986913395) (lf 1130537662458789992) (lf 7986913395) (lf 7986913395)) (lf 3490145))) (node (node (node (lf 9740205152082650513412) (lf 13087604776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1007679) (lf 8855256902879259574312) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 9371954905720602493000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077753) (lf 140753058463766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 1080963973643681827) (lf 1269899) (lf 1269899)) (node (lf 117111747322053) (lf 105564659515436) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 17180876808) (lf 62129453998121) (lf 62129453998121)) (node (lf 9482770506746634698944) (lf 1044949469739221048) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1384489) (lf 1144050655733727352) (lf 1384489) (lf 1384489)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 15973179502) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3506485)) (node (node (lf 3691421747) (lf 1135012668878323776) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 9298122883533751631926) (lf 16711950551) (lf 16711950551)) (node (lf 68727597867061) (lf 180232) (lf 68727597867061) (lf 68727597867061)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93089501971846011145191444) (lf 16912613500) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810635) (lf 8265060184905422045248) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 127550328602632) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112709673787531) (lf 1116987276527599660) (lf 112709673787531) (lf 112709673787531)) (node (lf 499757) (lf 9150503887250951602216) (lf 499757) (lf 499757)) (node (lf 7047258149) (lf 131955623329876) (lf 7047258149) (lf 7047258149)) (node (lf 2072827) (lf 135251071254566) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 1116998271643877440) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 9371954890327439704108) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835670185) (lf 17181925396) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260681) (lf 1153035867104346182) (lf 3260681) (lf 3260681))) (node (node (lf 15570641060) (lf 900814493138354220) (lf 15570641060) (lf 15570641060)) (node (lf 132506252353741) (lf 138550545711156) (lf 132506252353741) (lf 132506252353741)) (node (lf 1080995317913796782) (lf 936856485035114564) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3293509))) (node (node (node (lf 2483101701) (lf 100065222246435) (lf 2483101701) (lf 2483101701)) (node (lf 65424633258007) (lf 1144052853481914492) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353229) (lf 9298113881832055013440) (lf 16980353229) (lf 16980353229)) (node (lf 69826975162423) (lf 140753058463752) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 96216999387271) (lf 864790088797028387) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114341567) (lf 9150593959243499175976) (lf 17114341567) (lf 17114341567)) (node (lf 15369543845) (lf 8855446079352376918102) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544902529118) (lf 114362363281476) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229469349) (lf 14227767331) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147973) (lf 7822284274044454305838) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722712109) (lf 137999715598372) (lf 62129722712109) (lf 62129722712109)) (lf 3490077)) (node (node (lf 11068532865973856059428) (lf 963865987433283630) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430134419) (lf 105565330604086) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 1130538759688732742) (lf 141303419363561) (lf 141303419363561)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 139647641436195) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558569) (lf 7822230227550390878248) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818512) (lf 112163608428616) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310192311) (lf 936857579513495572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704425491) (lf 864791188308672547) (lf 5704425491) (lf 5704425491)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 137999849668616) (lf 16577847527) (lf 16577847527)) (node (lf 141304358904033) (lf 130857722298476) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005338443943) (lf 1117010363385823299) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162629) (lf 9150593962542034059310) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1007672) (lf 130307900154029) (lf 130307900154029)) (lf 3326251)) (node (node (lf 11142328842320922066958) (lf 918834389206007862) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 65426780905495) (lf 9371864823832450269238) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1130537662727225452) (lf 16443662547) (lf 16443662547)) (lf 3228003))) (node (node (node (lf 1006739467) (lf 1116985077504344104) (lf 1006739467) (lf 1006739467)) (node (lf 1564827) (lf 7527136365566029725736) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 9298276015816687157320) (lf 1876163) (lf 1876163)) (node (lf 1693419988130267192) (lf 107763145932836) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 156134677839884) (lf 1116999922186387510) (lf 156134677839884) (lf 156134677839884)) (node (lf 7822338331541218279556) (lf 8855301941074556616748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807456308923179341512744) (lf 10403020812) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3187075) (lf 140753863868472) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174537) (lf 810740301567524904) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 9150449850652492824628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007367613317292) (lf 16510050422) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178809)) (node (node (lf 92487031301390908245950482) (lf 954873081829687368) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711950549) (lf 9298167919530025418806) (lf 16711950549) (lf 16711950549)) (node (lf 68727329169461) (lf 114354578178056) (lf 68727329169461) (lf 68727329169461)) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 134702322573477) (lf 1135023663994601556) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 9371864829330008408128) (lf 1827019) (lf 1827019)) (node (lf 9150688575524852891828) (lf 1044942872669356040) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 112711552868493) (lf 1144008874291871788) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362592311) (lf 117659019165736) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 138553498501216) (lf 7852564549) (lf 7852564549)) (node (lf 2072701) (lf 1153035864956862502) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1144019866924638272) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 9372062976718496792620) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150634525732254580904) (lf 16844783638) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 1153055658313941062) (lf 3162383) (lf 3162383))) (node (node (lf 90068884478223274941366282) (lf 1008900884195442732) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353681) (lf 9150548929844295155764) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 1130533261996294212) (lf 1974385) (lf 1974385)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 112159850332195) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 7379472340983537303592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523620447) (lf 9150548936441364922432) (lf 8523620447) (lf 8523620447)) (node (lf 140204444672243) (lf 738667307118788620) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95667176464518) (lf 918833290969448500) (lf 95667176464518) (lf 95667176464518)) (node (lf 1144019871287656622) (lf 9298239969427482083368) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274567) (lf 9372062999808240975958) (lf 7047274567) (lf 7047274567)) (node (lf 141304358953199) (lf 114362497499206) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6641602578041397330052) (lf 16643981347) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 9371810776238875213870) (lf 14027399365) (lf 14027399365)) (node (lf 62129722662957) (lf 16845684774) (lf 62129722662957) (lf 62129722662957)) (lf 3440927)) (node (node (lf 130303739076749) (lf 1144009972528431150) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 8855301946572114755638) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1044949473161969744) (lf 132507057856721) (lf 132507057856721)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 783718705078321192) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023605) (lf 9371756729744811786280) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821457) (lf 117661166649416) (lf 17248821457) (lf 17248821457)) (node (lf 9372063017957968232630) (lf 458774) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10182981059645083369476) (lf 918834390481076278) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 16844783624) (lf 16577781927) (lf 16577781927)) (node (lf 141304224686305) (lf 135255903092846) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 100617059360903) (lf 1117015863829921888) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124497688531386436) (lf 7896026217641687826484) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104396091597) (lf 13288824902) (lf 139104396091597) (lf 139104396091597)) (lf 3408175)) (node (node (lf 131403384938639) (lf 1080963975791640630) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134471) (lf 138550679928886) (lf 14430134471) (lf 14430134471)) (node (lf 9224480056519836713138) (lf 1130538762775740532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178857))) (node (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 2056371) (lf 7527172394363048755240) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 131955086458956) (lf 1892547) (lf 1892547)) (node (lf 141303956300009) (lf 129753378816036) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 157236471513110) (lf 1144014369366499382) (lf 157236471513110) (lf 157236471513110)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1130537656284774412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260675) (lf 1153030369411907652) (lf 3260675) (lf 3260675))) (node (node (lf 57728185999397) (lf 11275468840) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395977) (lf 109963242962996) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 107760394469432) (lf 69826572574767) (lf 69826572574767)) (lf 3522875)) (node (node (lf 12282388627) (lf 1144024266179592264) (lf 12282388627) (lf 12282388627)) (node (lf 2040021) (lf 9372062982216054931510) (lf 2040021) (lf 2040021)) (node (lf 136905641320629) (lf 891803990382395400) (lf 136905641320629) (lf 136905641320629)) (lf 3211639)))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 134152566751396) (lf 1117015862554853472) (lf 134152566751396) (lf 134152566751396)) (node (lf 2056403) (lf 131954281152576) (lf 2056403) (lf 2056403)) (node (lf 66528440377431) (lf 1044943972181000200) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 918828891648401546) (lf 918829992434565166) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228309039) (lf 139649252048936) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 139654620758136) (lf 16443580645) (lf 16443580645)) (node (lf 141304224719085) (lf 13959299128) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 1080973869248479267) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 100067235512366) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176133265261412394) (lf 138004682096662) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3277077) (lf 1153055658985029712) (lf 3277077) (lf 3277077))) (node (node (lf 11745452171) (lf 1144008873016803372) (lf 11745452171) (lf 11745452171)) (node (lf 1080987069898621072) (lf 9371954894725486215220) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129722695761) (lf 140750642962500) (lf 62129722695761) (lf 62129722695761)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 1179715) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220161190) (lf 9371720700947792756776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1040479) (lf 9298167925027583557696) (lf 1040479) (lf 1040479)) (node (lf 140204444672183) (lf 107761535320076) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14026940559) (lf 1008905279020367907) (lf 14026940559) (lf 14026940559)) (node (lf 1441187619047702584) (lf 9372080988917983051816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 9372063005305799114848) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 127557308317776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526040113556504708) (lf 17046683715) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 8265060175009817395246) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792429613) (lf 1130517866820010022) (lf 68726792429613) (lf 68726792429613)) (lf 3195173)) (node (node (lf 1062944631225090188) (lf 12080775220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 7527172402059630149686) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1085498367919587536) (lf 140751448268880) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 918826688060915747) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 100066832859176) (lf 516157) (lf 516157)) (node (lf 843877) (lf 139651399532616) (lf 843877) (lf 843877)) (node (lf 2039929) (lf 936856480001851414) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 963870381587324982) (lf 5838659591) (lf 5838659591)) (node (lf 97926090784102505085681668) (lf 8855256905078282829868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642341) (lf 138004279394312) (lf 66528037642341) (lf 66528037642341)) (node (lf 141303956119745) (lf 936856480001851448) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8486322024707362447522) (lf 1117024657037197347) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 130306155323589) (lf 9297978767246163886132) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 15570526312) (lf 139104127590573) (lf 139104127590573)) (lf 3309875)) (node (node (lf 1071961176664260750) (lf 918839886764146752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101255893) (lf 9150539923744552026166) (lf 15101255893) (lf 15101255893)) (node (lf 66528306159669) (lf 107756703088648) (lf 66528306159669) (lf 66528306159669)) (lf 3359083))) (node (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 1126004372394033306) (lf 8265042157312772997160) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1925283) (lf 8265105227498765598796) (lf 1925283) (lf 1925283)) (node (lf 17249018101) (lf 17181212708) (lf 17249018101) (lf 17249018101))) (node (node (lf 1843345) (lf 12885426211) (lf 1843345) (lf 1843345)) (node (lf 98531217821732469624815622) (lf 139649520484396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 137999715434516) (lf 136904835915945) (lf 136904835915945)) (node (lf 3416479) (lf 1153035866970128452) (lf 3416479) (lf 3416479))) (node (node (lf 10920940896786378440740) (lf 1080956279210246184) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1513262256791060552) (lf 8265060178308352278580) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192090799) (lf 138004279394360) (lf 132507192090799) (lf 132507192090799)) (lf 3440961)) (node (node (lf 1482805) (lf 1117004867438575692) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227720) (lf 8265042170506912530496) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104933028069) (lf 13288128520) (lf 139104933028069) (lf 139104933028069)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 548869) (lf 548869)) (node (lf 64325255864357) (lf 15033565280) (lf 64325255864357) (lf 64325255864357)) (node (lf 1558312547588390986) (lf 112163071557696) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 139104664461525) (lf 2097160) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5167751181) (lf 1008913530458210348) (lf 5167751181) (lf 5167751181)) (node (lf 4094074925) (lf 7822338313941447966760) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 9150666036628746534988) (lf 7315726437) (lf 7315726437)) (node (lf 1040507) (lf 114360350015526) (lf 1040507) (lf 1040507))) (node (node (lf 319523) (lf 963875879145463872) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 8855446056262632734764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 138004279394324) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178761) (lf 8560226107782356140102) (lf 3178761) (lf 3178761))) (node (node (lf 127554691580068) (lf 810742500590780460) (lf 127554691580068) (lf 127554691580068)) (node (lf 123709085556937) (lf 123157382692916) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 17181925432) (lf 140203773452463) (lf 140203773452463)) (lf 3178821))) (node (node (node (lf 1089541) (lf 94568939913260) (lf 1089541) (lf 1089541)) (node (lf 65424767508519) (lf 1144046256412147824) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980386013) (lf 8265096213702441074752) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260759) (lf 1107999865461932040) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3154239495) (lf 1135002774548742190) (lf 3154239495) (lf 3154239495)) (node (lf 1040447) (lf 8265105207707556298792) (lf 1040447) (lf 1040447)) (node (lf 15906676901) (lf 9371954912317672259668) (lf 15906676901) (lf 15906676901)) (node (lf 1153060609606910172) (lf 16509747256) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 95119098552453) (lf 1008918479804039244) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532530700077006856) (lf 9371765740242601426990) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613)) (node (lf 3391773) (lf 1153056760912593012) (lf 3391773) (lf 3391773))) (node (node (lf 33538124849165) (lf 918829991159496750) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309199059) (lf 9372080995515052818484) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 1044943975603830854) (lf 132507192107241) (lf 132507192107241)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 136350381768824) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558581) (lf 7084360464600666636328) (lf 35737953558581) (lf 35737953558581)) (node (lf 193520556818512) (lf 9298276011418640646208) (lf 193520556818512) (lf 193520556818512)) (node (lf 135805995245751) (lf 458772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3422740499) (lf 1144013269854748707) (lf 3422740499) (lf 3422740499)) (node (lf 17181450430) (lf 8264925065921484406828) (lf 17181450430) (lf 17181450430)) (node (lf 16577798375) (lf 1269883) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002305) (lf 130857453863016) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 88859811120682653817520134) (lf 1144030864524427348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 8265096203806836424750) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 1130538757541249062) (lf 132507057873069) (lf 132507057873069)) (lf 3326247)) (node (node (lf 61026049777679) (lf 1144013271063314484) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364932) (lf 9371846809433940754486) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 1130538761970434152) (lf 7986896947) (lf 7986896947)) (lf 3514795))) (node (node (node (lf 9740205152082650513412) (lf 954870334661230632) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11585104751533025017898) (lf 9150404808059149271080) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1892581) (lf 9150666034429723279432) (lf 1892581) (lf 1892581)) (node (lf 1693419988264583272) (lf 140753863868438) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 19059081228) (lf 1080963977066709046) (lf 19059081228) (lf 19059081228)) (node (lf 125908377247941) (lf 7822284272944942678060) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500509225) (lf 17181925384) (lf 66527500509225) (lf 66527500509225)) (node (lf 9482770504547611443392) (lf 140751447654456) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 31338833174565) (lf 1144050653250650179) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 16846274670) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3522869)) (node (node (lf 3557187603) (lf 1144019868133081152) (lf 3557187603) (lf 3557187603)) (node (lf 1843415) (lf 9371909859828724056118) (lf 1843415) (lf 1843415)) (node (lf 66528306044981) (lf 3758276616) (lf 66528306044981) (lf 66528306044981)) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 17046831230) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056413) (lf 8855355995265201438784) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618513108) (lf 17180327944) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 112711552835723) (lf 1135001672419213347) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107757) (lf 9298077839840896450600) (lf 8389107757) (lf 8389107757)) (node (lf 7852630117) (lf 123159664394326) (lf 7852630117) (lf 7852630117)) (node (lf 2089211) (lf 17181229094) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 1116998268757762112) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9150666019036560490540) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579048063176) (lf 137999849668630) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293449) (lf 9076843028238220197958) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 918828891647868972) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 139650057355316) (lf 132505178579089) (lf 132505178579089)) (node (lf 1144046262788374702) (lf 1130517868833275972) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 100066498052150) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 6641602578033813061672) (lf 65424633159703) (lf 65424633159703)) (node (lf 1135030266232471756) (lf 9371900858127027437632) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 69826975031351) (lf 140753326931976) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783705509597364358) (lf 864790095440904244) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819292335) (lf 9298167911833444024360) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 9150593984532266614870) (lf 1892455) (lf 1892455)) (node (lf 14093884496544902398014) (lf 127556503011396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413499013) (lf 15033172003) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399367) (lf 8265006131814288850990) (lf 14027399367) (lf 14027399367)) (node (lf 68726792478797) (lf 1130537657895387172) (lf 68726792478797) (lf 68726792478797)) (lf 3522845)) (node (node (lf 11068532865973856059404) (lf 1080959577745129518) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16309182611) (lf 7822284278442500816950) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 140750777180230) (lf 132507192074449) (lf 132507192074449)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 139648916652158) (lf 1543626759) (lf 1543626759)) (node (lf 66524816023607) (lf 8264952085320225423400) (lf 66524816023607) (lf 66524816023607)) (node (lf 23623114832) (lf 8855355999663247949896) (lf 23623114832) (lf 23623114832)) (node (lf 135805189939383) (lf 140753863868436) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3556941829) (lf 864791188510081078) (lf 3556941829) (lf 3556941829)) (node (lf 680003) (lf 8264952087519248678956) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 1269768) (lf 16040911047) (lf 16040911047)) (node (lf 141304358904001) (lf 135255768875116) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 100616656707719) (lf 1144031961552699459) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388872717) (lf 9371954891426951331886) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 2056248) (lf 139104396091621) (lf 139104396091621)) (lf 3391789)) (node (node (lf 11142328850567594852366) (lf 12214992950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672326) (lf 116560447045686) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880275) (lf 140754334613612) (lf 16577880275) (lf 16577880275)) (lf 3260771))) (node (node (node (lf 2885787659) (lf 1134999476013858856) (lf 2885787659) (lf 2885787659)) (node (lf 2056383) (lf 105564391079976) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 9372062992111659581512) (lf 1876131) (lf 1876131)) (node (lf 141303956300021) (lf 108862657576996) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6375530511) (lf 1135007169977434147) (lf 6375530511) (lf 6375530511)) (node (lf 8412634141899923931268) (lf 9150449846254446313516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 16845471756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195139) (lf 140753998102584) (lf 3195139) (lf 3195139))) (node (node (lf 57728185999399) (lf 819747500822282280) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 9298023803242437673012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 16846340214) (lf 1957999) (lf 1957999)) (lf 3359035)) (node (node (lf 12282405043) (lf 1080973871396290632) (lf 12282405043) (lf 12282405043)) (node (lf 1843413) (lf 9371954895824997842998) (lf 1843413) (lf 1843413)) (node (lf 112434676557187077582389300) (lf 127550328324104) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 12148162724) (lf 1144030863249358932) (lf 12148162724) (lf 12148162724)) (node (lf 2056415) (lf 116561118134336) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 1107993268392067080) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 112711552835717) (lf 810743601377476654) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362592303) (lf 123156577386536) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 139653010145376) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347516) (lf 1153049059096592422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 918844288233209928) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9372080991117006307372) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579047833768) (lf 138001863180310) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244303) (lf 1153056757825585222) (lf 3244303) (lf 3244303))) (node (node (lf 11745468587) (lf 1080958478233501740) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898653896) (lf 8855446060660679245876) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 1130534361507938372) (lf 62129856946281) (lf 62129856946281)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 112163273441356) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418983) (lf 8264916056523206393896) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 9298122889031309770816) (lf 794719) (lf 794719)) (node (lf 136905775538359) (lf 9395404812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95667109314694) (lf 954862087988478004) (lf 95667109314694) (lf 95667109314694)) (node (lf 1581121) (lf 9372026945722454507560) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 9150666047623862812768) (lf 7047274535) (lf 7047274535)) (node (lf 141304358887615) (lf 127556637229126) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113757855906) (lf 16644333688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 8265042160611307880494) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930637) (lf 137999849816102) (lf 68727060930637) (lf 68727060930637)) (lf 3490079)) (node (node (lf 95119165653132) (lf 864790094165835828) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531287650685304900) (lf 9150449851752004452406) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 141303419347153) (lf 1130531063778312272) (lf 141303419347153) (lf 141303419347153)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 4765048839) (lf 4765048839)) (node (lf 66524279119913) (lf 7084369471799921393704) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843409) (lf 123158724870216) (lf 1843409) (lf 1843409)) (node (lf 9150697582724241866934) (lf 13959299094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 12214255651) (lf 3691175955) (lf 3691175955)) (node (lf 1728707) (lf 7527091331768779194412) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 138001863180296) (lf 15503777959) (lf 15503777959)) (node (lf 141304224686273) (lf 17181818990) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127005875364007) (lf 1135030262339436640) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124497688531337228) (lf 8264961099116549947444) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104396091565) (lf 16845946950) (lf 139104396091565) (lf 139104396091565)) (lf 3457327)) (node (node (lf 855780147877691534) (lf 1116992772810670134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14967038151) (lf 139650191573046) (lf 14967038151) (lf 14967038151)) (node (lf 2007157) (lf 140754334679156) (lf 2007157) (lf 2007157)) (lf 3211625))) (node (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 1400987) (lf 109962437656616) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 136353133035596) (lf 1892515) (lf 1892515)) (node (lf 17249018103) (lf 130852890460196) (lf 17249018103) (lf 17249018103))) (node (node (lf 157236471513102) (lf 1144021519950659638) (lf 157236471513102) (lf 157236471513102)) (node (lf 56630687899719) (lf 123156845821996) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 140754333827084) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293443) (lf 8560226106682844512324) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 954855489643642920) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418185) (lf 8855337974269622157364) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 138001863180344) (lf 69826438324271) (lf 69826438324271)) (lf 3350935)) (node (node (lf 16308953267) (lf 13691387980) (lf 16308953267) (lf 16308953267)) (node (lf 1843401) (lf 9372080996614564446262) (lf 1843401) (lf 1843401)) (node (lf 139104664576213) (lf 140748628738056) (lf 139104664576213) (lf 139104664576213)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 16376045732) (lf 1135030261064368224) (lf 16376045732) (lf 16376045732)) (node (lf 1728667) (lf 136352327729216) (lf 1728667) (lf 1728667)) (node (lf 66528440377399) (lf 1107994367903711240) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 918828891447050372) (lf 954858789453594670) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516151) (lf 8265096200508301541416) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 139654889193596) (lf 15638241477) (lf 15638241477)) (node (lf 141304224653533) (lf 15570108472) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274378863047984037892) (lf 1144024269602144328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 7822239238048180518958) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 138005084798998) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 1153056758496673872) (lf 3293461) (lf 3293461))) (node (node (lf 15772016811) (lf 810743600102408238) (lf 15772016811) (lf 15772016811)) (node (lf 8855446076609772716176) (lf 9150666023434607001652) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 140750642700356) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 1597584) (lf 13221601413) (lf 13221601413)) (node (lf 135252682399922) (lf 6641611585233067819048) (lf 135252682399922) (lf 135252682399922)) (node (lf 17114603743) (lf 9371954901322555981888) (lf 17114603743) (lf 17114603743)) (node (lf 136905775440055) (lf 127552744914956) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14026940557) (lf 1008905283517022260) (lf 14026940557) (lf 14026940557)) (node (lf 175926223028284) (lf 6715398563727063498796) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 9372081019704308629600) (lf 7986798663) (lf 7986798663)) (node (lf 9445881521099197104318) (lf 129756331606096) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 963886874261880899) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 116559910174766) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130531060959739942) (lf 68726792233005) (lf 68726792233005)) (lf 3309861)) (node (node (lf 129753983254668) (lf 954862086713409588) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531287650685190164) (lf 109963377180726) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1153054011731837136) (lf 140754334384208) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408225))) (node (node (node (lf 40134925950983) (lf 918826693899681832) (lf 40134925950983) (lf 40134925950983)) (node (lf 499763) (lf 7822239234749645635624) (lf 499763) (lf 499763)) (node (lf 827459) (lf 8855446071655795523656) (lf 827459) (lf 827459)) (node (lf 66528440393833) (lf 1044942872669356054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 9150404810258172526636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 138004682096648) (lf 57731139051561) (lf 57731139051561)) (node (lf 141303419248833) (lf 1044942872669356088) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 8486285992611741450374) (lf 1117024659922944112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 16846225512) (lf 130307497500845) (lf 130307497500845)) (lf 3375413)) (node (node (lf 1071961176664227982) (lf 12886081600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150857) (lf 9298113876334496874550) (lf 14430150857) (lf 14430150857)) (node (lf 68727329415253) (lf 108856348934152) (lf 68727329415253) (lf 68727329415253)) (lf 3178861))) (node (node (node (lf 3020005387) (lf 918841537910636588) (lf 3020005387) (lf 3020005387)) (node (lf 4362575925) (lf 8855337967672552390696) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 8855446073854818779212) (lf 1990851) (lf 1990851)) (node (lf 16712114409) (lf 1044925280483213348) (lf 16712114409) (lf 16712114409))) (node (node (lf 1843393) (lf 13087801408) (lf 1843393) (lf 1843393)) (node (lf 12027736550504384708614) (lf 8265096202707324796972) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 1269780) (lf 136905372803301) (lf 136905372803301)) (node (lf 3449251) (lf 9076843027138708570180) (lf 3449251) (lf 3449251))) (node (node (lf 10920940896786378440712) (lf 1116985076229275688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1513271052884082760) (lf 9150503893848021368884) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735783) (lf 138004682096696) (lf 140203907735783) (lf 140203907735783)) (lf 3473729)) (node (node (lf 31339638579221) (lf 1135019265948090444) (lf 31339638579221) (lf 31339638579221)) (node (lf 778323) (lf 8855337980866691924032) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 13959299080) (lf 139104933028053) (lf 139104933028053)) (lf 3539321))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 64325255864341) (lf 16107307120) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 7822338327135587500096) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 107756703383560) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887797121270128132100) (lf 1080958479508570156) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499765) (lf 8265060171711282511912) (lf 499765) (lf 499765)) (node (lf 7852597349) (lf 9372026965513663807564) (lf 7852597349) (lf 7852597349)) (node (lf 1007731) (lf 127554489745446) (lf 1007731) (lf 1007731))) (node (node (lf 352291) (lf 1080969471201927232) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 9150593961442522431532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 138004547862548) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211529) (lf 9002947965552190685254) (lf 3211529) (lf 3211529))) (node (node (lf 127554691580068) (lf 819749699845537836) (lf 127554691580068) (lf 127554691580068)) (node (lf 132505178579145) (lf 131953475846196) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 891820488761327684) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3195205))) (node (node (node (lf 872488965) (lf 95668451541038) (lf 872488965) (lf 872488965)) (node (lf 65424767508503) (lf 1135043455203901560) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804045) (lf 8855392024062220468288) (lf 14832804045) (lf 14832804045)) (node (lf 69826975260727) (lf 140751447654408) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1215997189164187654) (lf 1144009973803499566) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953575607) (lf 9371909852132142661672) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 9372062998708729348180) (lf 16443547845) (lf 16443547845)) (node (lf 1139548161054703836) (lf 2097208) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125905692598437) (lf 1117004868713644108) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930667) (lf 11007123492) (lf 68727060930667) (lf 68727060930667)) (lf 3440925)) (node (node (lf 59926403915789) (lf 11678122030) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 1130531063107223622) (lf 141303419363565) (lf 141303419363565)) (lf 3490133))) (node (node (node (lf 1543577607) (lf 138548129792035) (lf 1543577607) (lf 1543577607)) (node (lf 31339772813353) (lf 7379508369780556333096) (lf 31339772813353) (lf 31339772813353)) (node (lf 193520556818512) (lf 9372062987713613070400) (lf 193520556818512) (lf 193520556818512)) (node (lf 140204310323415) (lf 891820483057057812) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 115460667555987) (lf 1144013272338382900) (lf 115460667555987) (lf 115460667555987)) (node (lf 565315) (lf 9150368781461153497132) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 16844488712) (lf 15638257863) (lf 15638257863)) (node (lf 141304358969585) (lf 135255500439656) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 100617059377319) (lf 1144030862041055299) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053954476615417994) (lf 8265105211006091182126) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 140754334040102) (lf 139104127639757) (lf 139104127639757)) (lf 3457321)) (node (node (lf 11142112669538808283150) (lf 864791193677463606) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 112162400469046) (lf 1761367) (lf 1761367)) (node (lf 111830139851395719213236274) (lf 140753058881640) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3539297))) (node (node (node (lf 1188989886728839174) (lf 1008898681950502947) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1564851) (lf 9297978760649094119464) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 9298239987019668127816) (lf 1925349) (lf 1925349)) (node (lf 1693419988264583224) (lf 91270471270436) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 19059408916) (lf 1116992771199516707) (lf 19059408916) (lf 19059408916)) (node (lf 117111747289221) (lf 7896071249239915102252) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751488355205487820872) (lf 76974068498444) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 9482761497348356702400) (lf 140753058463800) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 22542605918217) (lf 1144052854756982908) (lf 22542605918217) (lf 22542605918217)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368015970476) (lf 16375832692) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359031)) (node (node (lf 7717953587) (lf 918844284810657864) (lf 7717953587) (lf 7717953587)) (node (lf 1761481) (lf 8855446061760190873654) (lf 1761481) (lf 1761481)) (node (lf 66528305913909) (lf 107756703105032) (lf 66528305913909) (lf 66528305913909)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 1080980468466057300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810587) (lf 9150503900445091135552) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513076) (lf 891820483057057800) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95117487743109) (lf 1135001675037114412) (lf 95117487743109) (lf 95117487743109)) (node (lf 1024061) (lf 9371864816135868874792) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 131956428636256) (lf 7315693637) (lf 7315693637)) (node (lf 2056435) (lf 140748628885542) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1135012667535654947) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063144) (lf 1269782) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326217) (lf 1153049061244076102) (lf 3326217) (lf 3326217))) (node (node (lf 3154485291) (lf 11543904300) (lf 3154485291) (lf 3154485291)) (node (lf 132506252353737) (lf 8265096207105371308084) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788341934) (lf 1044942876092203076) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 105562780467235) (lf 1409392645) (lf 1409392645)) (node (lf 93694038668630720082395158) (lf 6715389554328785485864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 8265105220901695832128) (lf 1826911) (lf 1826911)) (node (lf 113039213253971786519593014) (lf 140753863868424) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 79174434898054) (lf 864790088998453300) (lf 79174434898054) (lf 79174434898054)) (node (lf 17114325175) (lf 9371954888128416448552) (lf 17114325175) (lf 17114325175)) (node (lf 7449944167) (lf 9298167937122211463254) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544365527102) (lf 134153572876356) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 9150449847353957941294) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930661) (lf 140748495216676) (lf 68727060930661) (lf 68727060930661)) (lf 3359007)) (node (node (lf 95119232770189) (lf 1116988374764159022) (lf 95119232770189) (lf 95119232770189)) (node (lf 8929188018558074372242) (lf 7896071254737473241142) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363537) (lf 140750776918086) (lf 141303419363537) (lf 141303419363537)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 139647641436227) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136297) (lf 8855247895680004816936) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 9150503904843137646664) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363734) (lf 11006148630) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5704425477) (lf 900819985864613942) (lf 5704425477) (lf 5704425477)) (node (lf 1614019) (lf 8855247897879028072492) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 2056200) (lf 16040911015) (lf 16040911015)) (node (lf 141304224751857) (lf 17181802604) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 127005875314855) (lf 1080987063388209187) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162573) (lf 7084369478396991160372) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 13154607172) (lf 132507057823949) (lf 132507057823949)) (lf 3457325)) (node (node (lf 11142328850567594819598) (lf 954863186225037366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12617996332616565440534) (lf 123157516910646) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880243) (lf 1130537662861443182) (lf 16577880243) (lf 16577880243)) (lf 3309923))) (node (node (node (lf 2885804043) (lf 1144006675268616232) (lf 2885804043) (lf 2885804043)) (node (lf 1466539) (lf 8265006128515753967656) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 9372081006510169096264) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 114360215797796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 157234323701774) (lf 1135007172595253302) (lf 157234323701774) (lf 157234323701774)) (node (lf 8412670170696942895236) (lf 9298023798844391161900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205487591464) (lf 85221546852364) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 900812294115098664) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 9371810779537410097204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929839) (lf 2097307) (lf 62129856929839) (lf 62129856929839)) (lf 3391803)) (node (node (lf 12148170899) (lf 1117002668415320136) (lf 12148170899) (lf 12148170899)) (node (lf 16711852233) (lf 9372026953419035902006) (lf 16711852233) (lf 16711852233)) (node (lf 112434528969722038816768052) (lf 11006148616) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 134152566751396) (lf 1008923973939626070) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826971) (lf 117660629778496) (lf 1826971) (lf 1826971)) (node (lf 2023543) (lf 140750642249736) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 819750793317302307) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 532543) (lf 136350717116456) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 136355548954736) (lf 6778560549) (lf 6778560549)) (node (lf 1711436586065756220) (lf 13153894456) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 55528357437477) (lf 13423370312) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 98967723868206) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052578913616040) (lf 138004279394326) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178773) (lf 9076843033735778336848) (lf 3178773) (lf 3178773))) (node (node (lf 11611234443) (lf 1116987275252531244) (lf 11611234443) (lf 11611234443)) (node (lf 1008921229187940496) (lf 9150593965840568942644) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129856946257) (lf 1130537660042870852) (lf 62129856946257) (lf 62129856946257)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1179683) (lf 4630683653) (lf 4630683653)) (node (lf 135802505322663) (lf 9150359772062875484200) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523604055) (lf 9371909865326282195008) (lf 8523604055) (lf 8523604055)) (node (lf 140204444672231) (lf 90169349013516) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9731956877) (lf 954862082686738484) (lf 9731956877) (lf 9731956877)) (node (lf 1441187619047702584) (lf 9298275998224501112872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 9298240000213807661152) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099734106334) (lf 134153707094086) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412490009117514285188) (lf 16912769148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 9150485876150976970798) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1130511269750145062) (lf 68727060930605) (lf 68727060930605)) (lf 3522847)) (node (node (lf 129753983303844) (lf 900818891184865332) (lf 129753983303844) (lf 129753983303844)) (node (lf 1531270608053633044) (lf 9298023804341949300790) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141303419314385) (lf 1130533262801600592) (lf 141303419314385) (lf 141303419314385)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 819747502097350696) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023593) (lf 7379517376979811090472) (lf 66524816023593) (lf 66524816023593)) (node (lf 2105569) (lf 131954818023496) (lf 2105569) (lf 2105569)) (node (lf 9372063017957162926262) (lf 15570108438) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5838659603) (lf 954863187500105782) (lf 5838659603) (lf 5838659603)) (node (lf 1613893) (lf 100067101294636) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 138001997414408) (lf 1908841) (lf 1908841)) (node (lf 141304224555201) (lf 17181868148) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 127005338427527) (lf 1144037459110920227) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912724082885) (lf 8855256909476329340980) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 13959913552) (lf 132507057627309) (lf 132507057627309)) (lf 3195187)) (node (node (lf 1071961176664260774) (lf 1135007171320184886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650887) (lf 8265096208204882935862) (lf 16577650887) (lf 16577650887)) (node (lf 68727597867123) (lf 140753998143606) (lf 68727597867123) (lf 68727597867123)) (lf 3228009))) (node (node (node (lf 13624270987) (lf 864785690750451747) (lf 13624270987) (lf 13624270987)) (node (lf 2056363) (lf 7822320299542938452008) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 139651667968076) (lf 1990891) (lf 1990891)) (node (lf 16712130793) (lf 134151425392676) (lf 16712130793) (lf 16712130793))) (node (node (lf 1288081174635397134) (lf 900825483422752832) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12027664485213765386246) (lf 136350985551916) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404841) (lf 747682759824424974) (lf 132506789404841) (lf 132506789404841)) (node (lf 3318163) (lf 9002947964452679057476) (lf 3318163) (lf 3318163))) (node (node (lf 57728185999369) (lf 963862688898400296) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192781) (lf 9298059832039456702516) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438291503) (lf 108859906113592) (lf 69826438291503) (lf 69826438291503)) (lf 3375425)) (node (node (lf 16308920467) (lf 954875280852942924) (lf 16308920467) (lf 16308920467)) (node (lf 2040033) (lf 7527172407557188288576) (lf 2040033) (lf 2040033)) (node (lf 139104664576181) (lf 458760) (lf 139104664576181) (lf 139104664576181)) (lf 3342711)))) (node (node (node (node (lf 1204363) (lf 94568939282476) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 1144037460319125600) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 138551351017536) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 140750776483848) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 918828891648401540) (lf 1008901980485435427) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523341879) (lf 8855392010868080934952) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 8265105231896812109908) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513900345131228) (lf 15838576696) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414891845003001860) (lf 13691543628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101532530700077023300) (lf 7896026214343152943150) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726059) (lf 135250333057046) (lf 15906726059) (lf 15906726059)) (node (lf 3211543) (lf 1153052362060709992) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 819750799357165614) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 9372026952319524274228) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171752) (lf 140754334285892) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211601))) (node (node (node (lf 13221798021) (lf 116559172468820) (lf 13221798021) (lf 13221798021)) (node (lf 135252212596902) (lf 7379481348182792060968) (lf 135252212596902) (lf 135252212596902)) (node (lf 17114587351) (lf 9150666030031676768320) (lf 17114587351) (lf 17114587351)) (node (lf 136905775308983) (lf 90169483231246) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114358941237388) (lf 1080962877555081268) (lf 114358941237388) (lf 114358941237388)) (node (lf 175926223028280) (lf 7084333445201925619756) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 9298276037806919712880) (lf 7986798631) (lf 7986798631)) (node (lf 9408965512754617893054) (lf 130855843250256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724216359) (lf 1117009266760155220) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181279307) (lf 123156980039726) (lf 7181279307) (lf 7181279307)) (node (lf 110016382146554406048989228) (lf 1130533259983028262) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162407)) (node (node (lf 1433647) (lf 1080962876280012852) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 8855337975369133785142) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731804368) (lf 1130533264412213352) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3440993))) (node (node (node (lf 1188972292462395396) (lf 918841537642201128) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1007677) (lf 7896026211044618059816) (lf 1007677) (lf 1007677)) (node (lf 843843) (lf 9150593976835685220424) (lf 843843) (lf 843843)) (node (lf 66528440393785) (lf 1044949469739221014) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10256777044238822162438) (lf 1008906378532012067) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681115941660810297348) (lf 9297978762848117375020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 138005084798984) (lf 66528037642313) (lf 66528037642313)) (node (lf 9482770506747171700960) (lf 140750642249784) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8486322021408760414342) (lf 1135039058432458864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 15838961772) (lf 139104127393965) (lf 139104127393965)) (lf 3391797)) (node (node (lf 8781505959233624260750) (lf 954868683783176256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868629) (lf 8265105215404137693238) (lf 16711868629) (lf 16711868629)) (node (lf 68727329415221) (lf 114354578161672) (lf 68727329415221) (lf 68727329415221)) (lf 3195245))) (node (node (node (lf 5167489035) (lf 11544059948) (lf 5167489035) (lf 5167489035)) (node (lf 4362575917) (lf 9150485872852442087464) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 9150593979034708475980) (lf 1990819) (lf 1990819)) (node (lf 17249018089) (lf 140748494667812) (lf 17249018089) (lf 17249018089))) (node (node (lf 15033958544) (lf 954868679756480547) (lf 15033958544) (lf 15033958544)) (node (lf 1035945575462789314) (lf 8265105209906579554348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388457) (lf 2056212) (lf 132506789388457) (lf 132506789388457)) (node (lf 3482023) (lf 1153049061109858372) (lf 3482023) (lf 3482023))) (node (node (lf 128104447402149) (lf 1134999474738790440) (lf 128104447402149) (lf 128104447402149)) (node (lf 1513271053890756684) (lf 9371864822732938641460) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192058031) (lf 138005084799032) (lf 132507192058031) (lf 132507192058031)) (lf 3506497)) (node (node (lf 64324987412517) (lf 1144026465202847820) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007711) (lf 9150485886046581620800) (lf 1007711) (lf 1007711)) (node (lf 139104933028021) (lf 15570108424) (lf 139104933028021) (lf 139104933028021)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p28575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a832c4c720c941e62e4864e9f2f126428e85a50ac91fc623b858a8e8b04347cb463180ce170c31887f10e8941de31f823e85df0b3c177507588ce162a834c2cf007a41a2033c10500cd41ce28c853ea0e3030406f447388e611d4011506f859208b4820905920a341443c9506d80960192835c2d1093200f4195906986c60bb2832c49d20c93f2e16884c506623f2a833c4b905f1403e2c382378c66120211ac235046e09ea3fbc5a520c11fc63ba87f682bf04340af478b8fe21e2a034c4c7065612742894067897e403a000c067000201a2832c32b0a19418e163802d05bd418628e858aa0bf172434d860ca0bb3d6c398505b833a09ea82cc1050982051282bc2c9020a13040a282fb043e0f1c32a50398446198c103825920714156006801d094e0f0c17750538f0e1e42828c7b90e85413e209836485bb00b416e504d890a13b2825c4770b21412627682f91fee1f4a823c56308ee18327d4c05b1f5141162e484a70901163e167858ea08708b481c5041897a0f2c17d503fa04e012c386c7d900ca09063dc870c847f08fc13382408e7f040c39f503d8c1a07c42b55039820a40e281dc58b0b221b1c35d47158fea1c5281cc4b500a2051217fc2d105fd40de08280c1044605143a0c0df0e8240d63f1872086070164181503382520872818cf3501e53e5e02d8f96a05f0f5c17f502d881a101c15786baa05718ec38e4615821600ec0994611852e10d47f1456b8c2a11a430845678ad6119c2b3474f8fd21d3a814c5e30bce30aa813c4b309d94096255813aa0470ab411c502188fe008a08ec1030062069c08e4ebf8b92406232bc5c90c25194e32984710cad3af675e8ebf0b2a3aea80fc2a91f41407640e877384ca1e0c3b9501b902e1da63fd8768a033132c35986508d6b1ad41548588a02f01cc04c501581c602621d2c3a50ba51fbe40087eea02701cc0575011821e065c011500180964002807c2250289403600d8480a017130417cc2c905f140260f6827aa00f04342678480a00b163438249bda00a270c2f089bca00b178c2f38a128e77018c39d88010e0d400e2c687d2a0030b2417c80630f1f1e3c3ff87049f8f00647e34fff863a0c4466b4ffd832a0752684cd7f040634223d2c7fb0f491736240868f0b9a108a7fdc3370a192016261850e8ff30a5415c46fb900a1bec3de84488ccf202433386fd8dfa1fe27fcc2c705b93fde3ff878e9feb103c21083669fe7089452b4ff18206047234ac6830d29172e34785ca9fdf0b1c244831705b91dae7a6858a8b97172c211473f8406122c01a811e84b3096439f87ff0ed5027e30486a28137026c007809e9fc73f8c2244fed8d1a10fc32586ba9ea3098c12d8f509fd70a547df4fe98c0a17d42404fe7851a14f434c4fe588963f8e15e8fe18f861f143bf4fdf8d1610a42fe86a68f5b0aac35e43d187a21eb439946a588561a92377c68b0d461a942e484a109011bb600586ef0dd93f7629083469fb71a3431986bb0822174a7ecc44b0d5e3f5e40887ba9fab0ac435f4fd3893a0ba27e8c49f02fe14427e7c48b02391c7615786b88def1bdc38e4fcd899a0cb47d74fcb87ae0c127e4c44301fd3f1e00f80ae9f8b07d413d4fc3884e0daa7e0c1ed04753efe14182bc8d7f1a3435f4fbd856a03fa7ddc2cf021600fc011436189460d84174471990021c623f8c6f70fe13ee6255803f05d93ede3dc878a9f6b200439d4fb3898e3eba03cc0e300f13e3603b80ae8e5f3e343974fb185a20c027d7c2d106053ea61688fa89f5b04940114fa39f461cba7d5c56d03b505863468161099e134c35f4fa989aa0c0a7d3c10d02c13e961f88c149f47204c3dd4fa1832a076a183c2d1060d3e7e7c7844a9f3b0b4426a83069f37043426a816087470e8c1e24f8789123e1a38dc7e30e351f863fa87e08ecb172430647038e061d927ccc68b0d491e1e40087869f2f13540af4f958f761eae40987aa9f273d6c3de474d900e1d327c8c7bb08953e3e7a087bc9f1b204c40147af8f8a1eba3d6c6fd0f593e2e29285a29f131d843fd87269f0f123c2d14f858f7a1c9637d872501cd1ae634686b89f071e1c40087d49f03038c0574b2785320a8c5934f7f822a39c27bec51d0ac53dee3b087fb10113de60ca81d69eef13142864517832a157409381b68a2b145423285169eeb11c423b85869ee7119423385869ee31c0440647e780f614947b247e5900a14dc37d87e50b451bfe37f87e69edf0a2c7a84f6d9022200a7b5cf411ebf0a1c7af4f69848609bc0ef4f67821e044413d4f65832a06e27b1c68b0abe1a9a7b0c4e10b411a5e34186969ebf1a0c2f186969ebb1de47adc8070e491d267a582b88dd71bac3a481929eb3048c0da475f900e1d7a7abc2d305aa108a7aac39f07713d4e1cf83d09ea314dc34c4f4f83da3d360ca827a9e973d043bc4f4983c608ca2c7c4a705dd16363ff873e81671634237858e816302c400b80b29e8f1ddc15c4f45903a3d0e15c87818e061e023e4c6eb0f92118a3aac7e90ea91d4640987509e83201c4024f3f852e0af479ec0f51e771ddc79cc8130e5d3cde07a8f3590361cd63e287349023204c4084f33857a3cc640888130eed3cbe3bf80e90e031c0439542c1932e02144fd42bf8582096c15f4f2d8502039a795c435052e03ca794c34306c93c9e64b837718e9) (q (ReplayFast.packedGroup 6 0x446e2aa8f98a2331e9c22251178aae445604981b8a2270a9479b86aca223134417f510f8a4a06e2886cf7b041d3dae7b58814a2170ff41da51098436441e13781b6a20b09a40db51038bc21a5a880c5e1212d43fe7b686968eb71d6c40d50fd8c5a1ab287dc29f21f3188435650f783fe1db287ac285010a03ae06880eaa1e713240ad47af8f5e206a728c4a9026937ce30b823c9bd3051c0ea4de1893e04d2028ce5100a201540298de080a339446f980511bd13946023804900963942877c49b21dd43c687890bea14f015c853436f891600ac38387051f6a1634081811f06de0a140c79084a1e31cf41208000a10b12d4024836f210a078c14d87570ea60732877c4c30b5619e428750ed80b2424a875c5ad0a210c1e1f38306a0a30ecc82847e980ae1fa23f8c4710fe143a63bb82bc87ab12ac1ea50e782fe04e2872c15d1e9e057a871c03d05d53f76255803f05e101d603a8fdca1c311dc2338612a1bf009c022806287ab00fc17743d387aa0f4c21150a5a14a1c1286ec49d066a1f1286dc02700bd1f1601e87c4a16305fc858432b893a0caa86cc7a10e11434610290d0a1af126c33c850ca1ab090402f50d3892e3fe2197c4c7065d401625d80272009434624a811ea19f12e4866c0272001432e1a18522a19307b411e50c789760124802c1c500c64014082432f865e0c0a195c32b05d91e3e17c878f00c1431637490c38e22021a860cff91f0613aa85fc0370406047a85ec4a9027142ee0f682ad047942e62328faea16f119409b50b581260da2859c49f026d41062619040a163132424f815f02ba04e47a78136a15f12ac09c50ad84d206e2855c4ab026d0dbe25a816f02090da61b4840b06dd42a62ab85baa0fb122483e87faa14f074c2678fa68fd3074c3f44f6f9ede1fea852cff705f1428e2f884809fcf1eec224479f854e0b121bec033069a0df23acc4490eb21ef21bec37d0f3e1e743c38ff71fcd42862cc8e74a13f07b410a509d83ea0e9284dc19d090141262598489209142667b98804a12b130c24c85a50a1d423624c850ea1070d2c7f7506f884a1a7a82fc5c90cda420a82bc4870cc613b23fdc0330ff5414624982de8de31bc40535045893a0bb2820c5ab0a1940fe262866f20f1286613782388e2b274c06e8a188de31c54378478988320d9a278c7a10f1113be278845b09dd402e03586ec9ff70d1403c4f69855a3da27f3cff908b60be27e7c67d07893dbe7c188069027201c24480370faa1e1c16f4807891213aa400d00b20a240923ffc4571cf51fee1a68fee8feb128c17647eb8a0219dc33e85d309011fa6267815c8fc71c6c00547db89aa0c123e8c4c706091f3e02a90568f9b0c5481f47cb896a423212cc04904b1058608681608f8b0b3c84a4631844a18c23e1c2cf20891ee602a906e8f6f0b24820410382063f3a3dac6831fcd027e345809e85f712747fd41218206048208dc1030235047e081811e85b70b1c16d42e1858e0b820a1c2c905f5041608281428d631a1435846ad8d0a1ab2355c6850d551ece3418f6e85ef0b2417b42fd85920bf234cc6830d311abe34286ae8f0719b482f47378f061cda396c7830e591d6e3e2875a8f4f1f143e147758f8a1e9a0c9c77503251be63ba86f88e1f1dd438746f58f721bd23c9c7b90f251e6e3f4879a8f2f1fa43cb47478fd21d1a3b0c7fb0ec1171e40385c68eb3201c3ac4757900e1d5a28dc8130a35101640984048ecf204c3b346f38fc61bca1a0c7f506811e863fa87a08e9720043a546e98ffe1ba22e3c7eb0b8d146e3ed851a88c71f4423147998f9e118a3b8c7cd08c51dbe3e58462880b1ecc202475b8f6e10123acc7b508090d063cc834084cb1dc413247578ede09920f5c75b03d51d2e3ab81ea8de71d640f541938e96064a005c6f300151bc6378800a8dd31ba400546f58dea002a37cc6f90015411e34d84a1208d419e23b8562a0b3133417f404f809e419a812c05520b10c0e16883028923042c81243a58d1e0e9208ec4910239402e02a900a9fbb0b4c7ee46a58d161a9239fc1730e7d1eb634687ac86c30b3c1b04fd3859e3f4a7e8c4c91fa1031e07080c68ba71a3c2e946b78d1a1ada35dc68d0d751af634686bc82bb04340ae415b821a056a1a3c2d3068d04ee085813a8273042c09c4135821604d209bc10b026d0566086815885d70b3c17542f1859e0bc2291c6910a451a8e34586a28d431a2c350469f8d161a7a182c2d1060907e608881f8875f0b541d74133821604ca353c68b0d4d425e147869685db0b3c17642e9859e0ba27f6c2af1fd93e6e02d8f9a9f730b3c7dc4f6388563d8a84ac35d05d9400e13782690475051625a810520060512180c2d1078e0c02849c4cd1f5d41a625190689e9f0ab47a7472b8e5609943e28770a107132c8415091887e3f52847c4cb0a3a120281cc16d207142360b6866100ce400e80184eca05f1344817508b876a1ef43d1c8070f4542260168064a10f3d7415b42df858e0b7a842c1050289420e359864ea0bf128482f50818052019216ec2c709120b7283fc51d0d66161a7cec05b1f3941f67c19026a06f014481b463182d6012425f865f0c613f662198fd88fbf20043ef507b89260ecc2f7425982d6089412c80668e271ffc38947418096030411683cb0e8241623b6c8130eda0992390c7210fc6) (ReplayFast.packedGroup 6 0xdbc23984eb0faa1f4c3ec8fb50b1a09047f8811f034a06843a09141065233346a990cf21be42123a0c3c319fa08246b34473863a33321b7c11d02ca356c07180e105b6008c236847b04ea042c0da810d1a6212d4693816906fa355c23982710b26158c6b7869b1ace0dbc184831109be0bbc6a9830519fa086c1ef820911810dbe6ab8d5b0b32042c693810d1a6205a46758031198a33340c280491042018c05f80a106dd0df66ab8ceb0842103c6a78367062e3dbc2c9856485b7355c0b28d5b19d6108420782cf05a2353c1b38317069a0cec48a416599d6047421080e1081e038c24c82db08e6059401182cf05a2353c6a987411aae0d9c1a6830b122a33340258835017e0284400850906f9200667582cf1a9e0d3423c849904ea15940da8d6f059e353c1688d53061619fc22b850f124a058c0bf8435233e34c414e88008e83038c07082db02ca008c239811d0b660b446a982cf1a9e11e424c827504d6103c138833923b6471433f86770d4635ac6a48563036a3f448df8d3104760894468416585b611cc08e849904ea103c085847b036a05942d9833923b6158c260d1c523a9059616d811d093233ac210840f1aae05946a78367069a247a0b2c10b1a4e00c40868d3104e20cdc67e82ef0786359c10d8209098221540b28d4889830434698816309823332239c0e101c611ca16dcccd05b6058c3a08d4f19d6047413a826b23be355c7fa834d06323ecc1988d530096478c26184c923c2358c69881d719f2071459c51e389320df61be8593239e143a7d9cccd0e82353c08e82db23be355c18c8ceb069a3fd40b1849913ce02fc7d991e184ea09ac07184c30992075c05a51df82c612642d983390a2247766a484c902d634c28ecc46f0ad1475e3c6870f000121fe34d8d6e85b71d046a78ceb04ea09ac16d84c30992131c6b18d3103ae354c666805501c60c3c802887e9f970c2419890cf1aa50b6e3a08d4f004a047424c8ceb19fa3f2c2d2851d23ae0c2419883391aa6355c7fa8ccd0082012c1a6856500c604b4092870714921e1c06882da9f9733f43a08d4f004a047424c8ceb1ac6476466691cf23b6355c18c90cf1aa60cc42898fcb02fe34c28edc4990b660ce428651d980821d0608e8499007e349c66691d3066e1d0443d91cf0a19475e0098015093209c420e87eb8b4a147428687eb0a2113067e58d5309820c4c80051d58cfe1a8a7e5c0490fa23f2c68783c71ad603048e4822d0e42037a3a0ccfd199a132426384c51a621d046a94fb38a2221ee2d88d6e823b21ec7d98d4f007e349c666811d23a705c46a451cd8992144a08ec87b1abe33ac7d98d4f007e0094693811d0e7a09048e68ccc8e8335ac3a08d0ea3a31cf412091cca39f19fc6b751cda392343a7d9cceb1abe21ec2478351199a00948e6830906360c3c7d98d5aa39b3fe43c6870f00c2472e0238d0e9f673ecc6a951c9808e017a8e3c3090001471624d867d0a19435686a873ca38710d48cf51c1808e41c28dec4c902b93eee1eb823c90ff02d467c487b84ea06e421080e1081e038c6af8ceb1f76349c0d3887b06da0b3c43f802290f7349c0d380e101c621ec1a783511aae353c1678023021a11b469882ed066a33340c2816710a13eee6758d5f04ea06e407080e302163eec8de80231a9e058c1688351091e00cc6a991bf1ff21e34666870f20d946fe1878ccca37b03840718137021611ac011487d852e0aea43dc0e101c621ec43e8022813f10a404f51bb810a03a28dcc1470311153e2a1854f090146de3b4877aa36b043c08681d4a367066c0ed51b18a9a150424051af8bee181c24051ad886646ae87c91a99fae11228d3c47108ca184a87cc29f21f146967c98448a3473e4c22551a181ea3e8c226519f81ea3c167d184489deb0e6c1b44e219dea38841878f04a33b0c6418b8e2aa3373bec70b831d1dfd46660a381d8a32f15cc765516984fe45a28cac1490301077631c843f0d7507660ee826903b1464e7cf87b4a323051c11f518f8b0246128c6c64b0479462e2b58ed6a313051c8c3d00303ad461615886bca3073d04880518189a6056a8bfc3ab018d45f608a825509c239f28b9c43b054a18b48b95161a2c220228bdc57322f30a9421d86aea2ef13847644211850a045412a8210a2eb1a1431081e3203a1ab2333c667212d45ce06e86b11e6a03da7d5c0a11f5545c62528134a2df18ec35d4f7b9ef608328b6c1e3049208328b5c1350952129435350f9886643e28b4c18f035944362f5910ca2cf1b1c2c0902aa2cb141c0c551638bfe1a8a8b0c7a50771457e0a99022a2bb15442a28480a24f10dc893515b8baa425a8acc2990d59455e14485eb0d2d455609181ef042945260479148a2a7065415881daa2a3094415c514f824608528a6c4c90a19452e2b986aea29302240115147824606028a2c1ed0431450e209836aa283128c17747a98e921a5a381c7030f5144fe30b823ea27b10ec87d513b857244e67a58698a26f04f4118510d8512443434b5135853a10e406e862301ee08cc399c7690e6544ce267815aa263160415881d700ae076a897c8110d5d44b60f983a7874e031a895c1671d0d44a639687a88ffb1e043fe51278c3e1ab2892c1b5094a04e2891c4e10b4544862928698a03718840f1813f0d5a406c118511f8baa086288ec0570045))) (q (q (ReplayFast.packedGroup 6 0x357c0008025023a353c01685b30206354c082804b0f1e09d4135811f06920d7c01880630e0e1c143c38ff70fd6434c6b18d27009e3f4467c81d7123d047e6af80010b6611541ca411d866a0472082c309061e0c4c08f410389820c24081805905a200948108d31009200043c78d5f0fd6358c082874304821cec86d8cea8e770c24168902101c641ac6a783191aae16cc1af8741013a06cc0c044c18206016467c826b05a20094810827503aa34c40248001098e1e3c6af873b19d64014260473b820609ac1688025204209d402c81d51a62012400084c71abe1e3c67780650e0a163408284c18fee358a081c2d1004a408469880490002131c3c78d5f01c2038c018802308f233bc835810b1a9e349c24b810300ca1c1c3c38fb521a63fc41a48d6e8207126418483191aae16cc1af84c10ac100960008d5f001a00c401e8d4f004a0c3c18c8d531aae131c8e791da804b00340188cfd0076349c01e8d4f004a1e3c6a491cb0e76040a2b2c0b72025040e24b90be8003357c0008103061241a480741038206356a235c10b0076008a081c001020600f401d878f1a4e353c2358cfd21e23522081c7fb0aca0b44000878f1abe4084081873d1a4633dc0314d2381c2038c02180490046042c691473d80021fec081856505a240843c78113030a36cc03180450e7a018a6d9cd5f19ef1c1c3c3907a8e7b038407180430092008c67b80b71041040e2b282d120421fec000878f01c6027480a819f1b66040c39e824100c6012402280b719ed36ce6af80e3013a06cc69347fb800233bc6af45658002357c3fd851d0f1e357c0718d53009612cc67780630e0e09043c38fb50fb236cc83d809d007a11ac6a78cfd09d6409c16f90510b26196c1d88d67208e159283dc34906be0d8c6ab8fef1a9d36ce3c78d5f033e06cc0818d2699df038c6774d6f833e02723fdc0010f1e357c07187fb19df00946774d0f9aa6043402b900101c2038c012802d00460b3c6a74cef805a00ac6a78d2706c606cc04e448b80c61c147fb8d0f0f6e35aa000c48b1aa600c4021878f1ab60c5425990cd09660c54852800119dd33162448ff8924b24942b047fb998a354c6ad8d63095e4002245c7fb0062016c6d9826b00b209d40ea800d0f1e357c6b7907b091634c283dc3270239122e6b1848b0062010c08287430482018c807cd5b0636353a082c4bb020a071467c4db384d600c402c827500b60754021878f1abe1fec6b7887b1ac6353c6988cf91ab633ac18d900490f70c9c43d4d6f8a3a13342d4858a8ff709ac018805904ea016c0ea801b0f1e357c6988cf91ab633ac6878d57096a009c18e90c721be358c38387050482147426687870b1a1f643fd90431a9e35ac3e18d67090e13ac2c985890d6635ba48acf9f0d3121ee1ad8fb88f1f357c3c7847d999a11f46ad478f82c612646d9810b1b4a00c400e887b098a1e3c28e85a5201e42523c7cd6302c636cc6d28ccd0062245402d8d5310f61e3c2628499061219dc289478f8972058c6d98da5199a33ac013803100861e3a43dcccd23ba21ea48acd3102d6352243dcdb302c63694018800d2166126400e891510f6143a48ac10b093209c420e867d0ba612042a283f91229369601d8da49b6733348e98d268f171e2c83d485990b236ca6d2c4a5036604da42cc8591b49159620785670aca1284351447981c2038c23c847b00450dbe253836ea10b09d40718099013600ec0db507f861e0be2810c0e101c6043402d8022800305dc0004ff587e23f727d9c3f507ca0bfa7b7c43b01e913c62788ff89e8f13441824d8f890a05bc2754d8780ae02d268fc28f0d3133a606e862d1a3d33166ad83151aa52ce679c8f46924b41fc37747eb8932006c00e8271083a130c3f5491f817602c23f1c7e301a5245624c851090ff0c4418b8d8690bb1b0435148598616363a260c4c10a1920d62f885d2900305fc287436f86660dba3a0c499081e144428a846f0cfa19fc35185608e7f12e480044c1881e1302245c02b004e33a2239c70700bd0dbe1e182e8834b11dc2b441a18b4e132c83f41658a3a401a08fcd4f1aae047625181a0806305946ad803108fa3332018c1651ab600c423581a5004a04741b78309199a0c6c18e8d4f1aae00fc1ad8d2705d21d048e8811e86df05946ad803119d60474666800106de3522235c4890916353c01f8d2686fb04b40da436f84821f643838fb50f0e00941b78d4f09120b7c3fd83b11aae11ac276837d0cc235aa235c4af0966358c7e68d5286fb415c6b387831add0dbe01f8d270e7e33f20d2c031023a128c252804080630384071837d004611ac07180e106fa008c1688d53006205946ad811d034a353c1868ccd00961224675803306de0ec416f878d0e1e11f4031436f806205946ad811d034a353c07180e106fa008c66682db19d60dbc6b3847308fb05dc6a4447385a2354c1868ccd006633f48eb905086fb047401881a51a9e05946ad8ceb04ea042c0da837d063633321becd5b0216349c0868d3102d2061442c8851010a20841c4885c86df356c0d28d4f091233ac01982d11aa60dbc32d8d49199a05dc3e6436f90fe183216dc0e101c611f481041a589460ccc0d0c35b05d900c60b28d5b198a33ac08e827501c2038c6ab82db0046042c086846d08f606d46938d310062122c25a816906fa) (ReplayFast.packedGroup 6 0x3cd23f3c28f0fcd48061479200a4a3203c34a4025804a06d2743ce8702ee37c2927c73101e549366678d4d02ee3572901c123042a0a3c13784931eb21494901524b89ee1202924cd4d1a6605ac667515b851e1c8c4018d3122b61a6403d82190a4a491e13781b8a48b131435f52438c421a1a920cd851b9205dc672523f8a1e201426286b8875f0ebc211523d88720a9421b80dd206148ee1519126a2430a3c8905239854e08e291bc1ed04713cd60ca81d51ef202842b68f351edd48d626481d6a46744cc8c086b89e6b3cd48bc521d856248726c5c5511b1548c61a786988c7b07b43008f4f0d1e18f2917c2830d2d48b632586bea457204448f52298bfe4512913c5550d9e1302392c7250ef1489614080e88c7b07b47a782ad0d2218f22a1c5432195477e3bb87790eda1d340f091dea447132c32c52218c2e15b4358521f824606f290ec5850b0608a290dc5ff04314866360863b205a1a8a90bc2af0c7608f290ac5570379484e0c681a8838f071c1ff80f49e7f10e479f51dfa3be06a20ddc69b0375484634d821ca41f09bc10a4ccd85023332906c5530d49482e0918555200137ce6f9891ea413141c2dc43a783de0e9a8e8c29723a1481e08890dea40b06541588581066a43342698f78a3fb0a648fe4faba2f23eac7b7520380f6480634c8f711a611f9e7a08f5b1a621f9c34c5143880e450a890cf411eb644828ffc691033209ea300c12f0c02085a0e3cf390ea2071c3b651fd9006203c8fdc7e31e8547e614191cea3ef0f8465851f5849a3a9a8f9d1d101cd439e09790e6a3e321fc3bc51ef8d8e40aa8f6c5b7031147ae1cb85bca3d3037421c91e7856e479679d80f2a3c707843b651e181c207bc7a65169851e45a407351df822608528b4cf71212d1d3e8b487298e9e1ca28eec24d179d47568ee91d51555477612b824b17d1411e7ad9046a1530e1c85451db825a405a8ebc60d043147561268a60a3a709bc0eb51d19eba0af28e7cf3921d1472e28e81b6a243448482351bf8246087283ac46520e9411e823918d84de21fa823d0470371452e0f6887ea28304fc1258e82a27709bc13a909aa23f09bc10c511d83e2174a3c5c78b1a45221644188850901444e29b8af29fb707c42f98fdaa1fb0db4199836aa1e31a64802d005101d439e300821ca12318e484850df83de008a869c49b043908a67a68f6703e212020e3c1c7045203ba867c28d0a7a1a644068701237541463249050a19b075c85f81daa18f0ac434686490c86426e7b3909b04f5429614a90a4a17f015c0af50ab87c230ba852c293164142560f8827aa11f09ec7b38199090141fe09781bca0fb00f4178507b87323b02835c585090141463218480a0930664865504780f634c2817c43901e9408614b80f4a01f160c865500d8b0216e2802c7810579400624982149fb314246c74fcb81ba10e40794f9783da1fea7a9c41906c937a629a86989b6704ac0c54da19e821a6231ec4810c7a055411d463d8c6a18f42404d8f8246062a6c5c12f1adf06540db457b8af615fc2404d678d0a3f6208fc67b023d12d625a8d8e9ac70a0c89d4d5f862241f26adc30d2091355e151914a90b310c47a9404f809e21626a9c04b20fd353e157918c8d1300a48e446878876444a28dc6890a3507ae08481ea8b8f1a1c2e346f382121bca3a5c1090e95064e08381928dd7041c375434185960d026a4c28b2375247e21d891e886f0a7c21b4d31851e03a2691c03720a1343e24f90e699fb0b4481747b780a61eda67cc03f21551f6e02d87da892300fc2484cf785561eb484786ba99df0ac42c2814b1ef133ae1bb844a999b0aec7ae91ba924b3ee483481b4923f0a94356487f9e82447c84b48638c1208623fdc147204510de21b90fc8fef10641e247eb84fe0ada3f1c43b1e72204407982270d591f3e21984488f1f10c422443d187a203ca3a0c06b005e1f8a39fc4490e7b3f5c356473b855a37a2260c5ff0d41124e137848b824606da23cc1d703b601cc88e446b8506440a22dc2690843155c0dc435f8abe1a9219ac2b10b021ae211bc637046d0b6e250816484d70384071846a828b0f5c329411f8d36047622986de820b088c0a241038bfa1a8a031c35b0ac100060008ccc809f21fc6d0830d1b1500e601c84971fe100962ab8098803b007480640019abe000424c80251ac6130c02785a50a1a147420b826b0b0e19dc33f86ba804b357c03180250206354c082878f0e7d018e0138cef19d5013e6af80250206354c08280010f1e0cdc6a7802d009e131408f404f80020cdc6a78335009e006c00e802d1abe00940818d53020a012c00084990f1e103c03190010e0e116c25c87871ff2358c1a4851d0b4a2492027c001066a19dc08e83371a9e00b46af80250206354c082804b0f1e09d4070826b01c60b6c23c80630e0a16347fb87cf1a620434011835f19f2013c6b1886305ee16942c583c71bd219521afc0250f1e040c6af8d53020a0d7c6b184b91a1d0d7e07181d3016e02b219ac001066e353c0168d5f004a040c6a981050f1e047e025848a823b000419b8d4f005a04746ab8d5f004a040c6a98105009612643c7842104ea103c0188ceb06ce007400d80631f960d3438387051ac61e1c2c6851d09863e5c7fc848123c606d4249817f1ace352469885c900ce35aa08ec0010672)) (q (ReplayFast.packedGroup 6 0x4dbe21a829723412ce659c80f4a6db095c56e536b886a0a5c8cf5369843217248ebc40123ad4d9e3d3844ca6cb10c41e64fab90223ce40ca82ad1f554d8e95a905da0ba3f2a077c2a101dd49be1ba926ea69f35247ae92769e8b0a647a291268bfb10a42fe5345831e0722993c61506d14ace08a8e7a9edb034495992b4845f0a3c7ad8f411a621a6403d93268383179c99640ef9e721d9c3b680ef038208ba358c5730876078c14f8685267e063c40a87310d611d4e7b686988d631d4c358934503913df624c8f7ca6534d3c9948b98a69f178c9a75361828e400c39d52afa55e2984526824514dd4d661228b989d83166c76040af9d064d64734400f801e0034057535f8272006423481f8a47f127c91f46578cae1aea9aec25104aa30e29adc1f904f517ee2ad85fb0d414d660b38df6a6af10fc8c24e7d84aa39f29aac12903014d4e2e781f884670a7411940eb850e03aa301c603043144de1439136a6a30aa498552c3855a4b0a9a7c5e1171d4d360f1932ca6970714746534984fa083a9a3c245179d4d1611680f2a6870a0c34c45cd89a217329a0c29d054a2fb299fc18f050a1d5a889c4a50315412e238904a99033d046f441ff8e9a1d5c0ff81aa98fb31f46408b090a7232da63ecc7d0a6a444a63ecc7d160946de0f18293252e46dc118533d9ee23222992c12526494cee2f886a2a6733cec94b52b7a56e039a99bc39b1d814cd609381bca667049c0c5524b89fe492a998c1b50a3a4cbe2528560a65b0a1c95692b4815b008400d80ac89b315c426c85a080ef01dc1a3532b87c231ea994c5e719454c9e29281bca64b02540da532385564b622e8c5d1075607e2990c55f25563d8a98fc555263b4aac35052c185524b02976c62125494bae9758b6725da2d52975d31d25da4baa98ecc3904922ec298dc1f504754c660a39317855a3cd298ac1e304194c4e0a392a7855a3de2946c29925192f7e9538bdea6230a646f841f78d1e07dc13d530f824a0602986c01f00220262985cf3910223eaa979c27d25e54c2614082bca60f14242dc53059eb64ad25c8c3e917213dc695a8f7122ad4c0e7ae92b4a5ab3d6c96a530187f20e5a7a1c28f1e854bfe092818a8faf1f5c29f4f43902a20743998f42a5fb042c0868182a5f702cc76a41038852040a97bd2f719294ab606892aca5f3049404a81bca5ef2cfc2b98c8ea5eb137c33452f385324bc612982baa5df154c34f51378c4244da976c245049a2e5a975c25317d14ba679c88111ede45e405081dea45b10ac91652e784a63242972c4391961077e2b681dea5c7094c60c5137853e09240f1843b123e1a1c8ba8817014206343b4913703a948b62ac90a38bf61a7a352c2af2459179621586a50d46151c2ac90a28bb7176c2f28462a5c303442f3820ea5bf131c24051bba56a2bf20e7c5d5039d17f62fe869e8e57078c39591baa30f0ab40a392dd0e6a206c48f91790c2e15b48c352dd9ede028496dd2db0e75474e8c887fb0d66474a96dc26f0ff54b6636482c4a5af0a9c36c82c4a5ab1de49384733851e1cca969c1f30ff54b4614a87eaa59f032406686f8a59b054c0ea52cb9ee604e2964c1f304f54b1e01d92c5893e04e2961cf39102237cc1378faaa58306543f388150e623eaa0e7c1130419072e0e7826103954afe09e823ea57b126c28784710c1d4aee24f81bca573165c34c50bf899242fa73fc0e71cfe4ade1049096a56b0a1c06880e6a21b03448864fab854a3eaa7e5c29d1f9544f64018f5e9ed73dac89e50af8bc63baa01fc03f215d4ace393876104151cce7ad8f4101ce081c84b423381ba10e4119873301e54ac624d860e8f530a0c3d452afa55e2d541288bb0a55f091c1258b66a55b3e241075251851e494469852ab837206dc01d90bca55300ec10a52a78c4218b465652a5a4561dda835c58320d54a8e26785868fc70a7c3f18722a54310ec15280f2a53f182421486a6a53b0a943f1529b85520b1294ccf391edf0a947b747f7884e1fdc1b64df582da37d263ec53d18f94a5e14982b6a1a7127c869529599f20da2949c56d01420762948d1850d7210fc947c4d30ca93cbe2798f2ea51b3d14357528b821e04340eb5289887e1afa79bd179054a10ec79b528783b6075c02b9012a50b05d46fb5283842a100409b505b8d22416a940c65d0461478e14e91e2a4ff0a7c21d891f045603ca84ac68f212949f601d821ca4f7076c0ea84cf02bd21762ff885ca4f33cc493bc27f057949d610c84010b97172c3064df3902237ca8b7c2af22dd100610a84a904310d4e1da840106a51ca621585530d4d06b639481aca4e714240c4527185320af20e6c573039949be26f85a2a4db07b46a7526b8a0e1702934c729035149463969250a4cf0aac36682c4a48b15f435c45438af2150a895c4c324893cbe26986809be30a0479782ba87a3188c1cf843907a11f863f08e71225637fa3f0cdf102de05d473347d78fc21f5a932c26f042606da931c123242240060919000a4c31b542aa91050589497e7028e8d02ce39ea6f8cdef02d237c27eec2f11fba00f40da525d899e162292dc6c505560b1292cc6070ab61a8292bc64d04793b1e264850e9c07380c0bb8ec6a4ab0a3c07352539d4e3a340b58e04a0630a9421d903122f12f7e5f4861f17bd456e79c915a9c330c3470c4f35854a) (ReplayFast.packedGroup 6 0x12a46ae8da909dd23d6023874289df35346b48d110cc6011c47a84ee9b533584348868d0b2616542c38d649a7f35443e68051021634fa3c5cdc31b22371468285c30f1535e63e68d549a8f00b48414d3f895634fa6a2c4a51ac134fe6aa8b258d221a3c168907c963f161c2d78ce48f9b333c028817f1aba01440b186910d1e12cc18a87cd059e12ac9f9900709a6353458f90571a7e19845928dd29a7f413427785931a7e018e348868b1ac2018c6ac4d3f8b32359258fc0510f9a4fcc26983150fa63fdc6b687b71a211f3658f8d511ad21224016804b02c61a3c34584a90e861f34383865b0f0e18341d88d14963f35440b18315009623d458f4d3b8d1e1a3469d4b1f890e12cc813880720ae196c2c98b1e9a77134c3274d39861a348a690c4d107ae193a68ac4890636418a686c485090e372c6dc887b1b513326348827704da1a3426690ed03aa16425f2c6910d1e0b4496f4b2589561a3c34583c30c1a19ec6ec4b1f9232361248ec68b0d1a196c08e48f58fb209043a148eba77a0f52180c00d1a0a0c0481b47b9878618323c9cd3b1a6e34e443d8d3e809301243e5465989a219623a1c31b2111041602482d10d221a3c346810b27e6120424184a90e861e4c32c8d211ba6198c08247938d1e1a343c947438d1e1a343a187938cb237123a1c68f0d1a0c6c6cc865987ae196233bc31506363622033c4850b2a13a2028c27304da08e40b184150836062433b87b9095a13ec27b84c3098e0f6402889191bb10146028826d04e608e46a68d5504ee09b40eb868d00ce34346a08227079623ac5f2857317c1019e03387430f264fa468848eb96462c7c30f8b2491bb36c4468cd9f061e33923dcc10b04e609b411c8189093e19dc348868f082a106c9f9848105a20f643dc867d0cfe142c46888f5123a36c446e830f1a2a35d46cb83cb0c6123766698cc9044a0f2c46e47b98312105420d82d107b209cc13682390f72234447a88eb123b33846d5830f1b3123ae34688eb044a08b468948f5999634e41878d368f730b44139826d0472058c18485090f7224646a3841508360b441ec868d1bb20894475c8f511ba187c47549198d161a3422b86de8f7334d46898d790f723602468c41508360b441ec827304da08e434688d1123224743168d811a8a088c69046778d1e1a3426286770ca14fee6c286611bb14fe62668d64a7ef19d46e453f5899616429f9c6910d1e042c16784ab09014fc66d38d91061e336a278c489090e365a1c1c34b091e13c41c153ef8db24a6a48ac3770a6a24524fcd3ef144614f44fc53ef8a7214dc4fe53ed89120c3481353eb8986133c0c253e980a60f2c17e478b840e1e2a3c4c4270f120f12917c299245d4f9e2b98d66a7cb0e342ab85bca7c70a5c21a8fe4a43b1a3490e51a1886a46829f0c43512294dee156937aa52f1dfc3d38448892b093494b4035806a1254090470d805a05dc259870d100d4c0e98182b6a7bf10d42258fd7123d4f764f6837313f11cf6219873c93cf0de44f35161873e03448b046d78dae1a8a9edc4e1049e19aa917c2830f9e4e643de87c71e821e04917865f057544e61418537227249da9ecc5ff0d4d4f5e2a986c30d3d4f5636a920ca7a71b4408153d185621ae29e7c4c705fd17f636785fca79b09f41298f44a197151c86553cb8ab2181435353c9854a449a9e3c27d25e14076342818f203a355a8b0d1570bd645829dcc28701cd4a2e15193989d534ee418d83151d513afe3c082be823f16d408f49fb850227ea336c66d1d7d403e0ce900ea21f09d4887800088f34a2c23c5175853e45d280dc247203507de07081f6a25f10cc89784488b9710b42e553c5851a1a5a9e1c28b01d127ee14589faa7832bc48d68ad2a77f0ca41fd53bd8786086239fc435054a1cfa9ddc017001a025a7d1cfa3089541f626a848086c70d8c83e53b99d5a0c3c75a53b785023f929dacdff1bf20c346fd5395a72a0f129d7c4650609446614580e69037446440d473d8e7a112a897d12f0f754e8608593aea3b706dc8ed81b8a07b09bc0f690cc93f70a3c57743a583e20e924f7c9ef13f64e8481e49ef93de27cc8d689c8a767155494f53ada49a4eb29d8c07b24494ebe08781b6a75b35546678d5d1ab635429d5c28324e14ea61ea8368a07b27fc1b989f29ab7012c6ad43ab894e40f2063c3ab018d4e9e87c8b14a74b0a948e15379a6f225ba9d1cfb905d2129c10e4e859bfa05ac74253a186e646b44e5539f8936127c10b49fb93f627ba9cec6210c5a30ca79dcf3b24ed4e6e8d786a6a73310cc39f5275875e49d29cbc42b06c90ebe0f783ae834b11a40d243af84e607c41d7538582164e129cacfb9043927ee1b989faa72704a402040918122008a9c8c1ed055e08e2063c1ef018d476623291d881e310d478280f0a71f0a5c15e49ab933e3f2c4d5538d8c16085a1d2c5f907494e2e3d183b4a713303c6a48aeca70f2ed47e58c32a70b04340c053839eb63522251c4a305d141f6251907ca7030abc321931aa6ff03749be4fa39f4603ca9bec4351e0a03ca79ec2971e794dee82886bea6f30dcc4b85377895e13aa884c12f09364422743d3771d0e3a0a9bbd3771bfe05b46fb537782de05ac74e537580ae48da86fcf6721be09ea9b9c47108ca1832802c283200a48ba9b8c4e50cd51d2623582830e91)))) (q (q (q (ReplayFast.packedGroup 6 0x14c00a836705e6018c0288db506960cec539405399fe00541b380630d221a3c34580531b6e12942b0859300ca36d4259881307620ecc6dc860d0cf636f2029ccff002a0d9c031805105ee0db4241805302860ecc53b88651ac20144348868f0d16042c6d284a519e2120427a856080a701441a68a850766014c6e14483802a0d9c17b836d19fe0144241834d150a0ecc6b4448399fe005417b836d09ae0bcc031805102860ecc19d8a7686db1a3c34584a90c1a196c33d867d1b92357c6e680511b4a33d217bccff002a0d9c031840d08360f1425482f700a2018c241836d152e0fbc53a448387ba29d21b6c05106da2a4c346861f15350db66b6868d207e357217bc3b10d221a2c25988130b2615846b042dd8966166c403414380a2372c6d28cf2823f2a3442f8a850902178427c8a8a823b1a2c53b8a810bc229fc33f8dbc80cb16c46de40558b6233d2029cd7f00a2217c348868f04da09cc085849f09021324262823b1a86374c1128a58802b005408e806300a601946728d850966415c3e98ff700a90196029836d2481015616e8d9e80a7047400a805506da018c22980650cb619d46cc80531ab63382032c4870d161a3436f8593249a12cc27587d31fee354416e8cce80a736040bb8ce0802b01541b68dc527ee01541b68dc51b221a3c346801508ca193c1e38d1719b6014c031802d249a01943828ff705ed005602a836d1b8a04746bd8d910baa0144348868f081a09cc20d810b04320f146828139040e0ecc00a8a4b0902336c269816b1a790476273868d023a1224242811e823b04743ea87d30fb21e1c7fb82410286365c66f82dd8966354a0a1c05500c6050c16e8d0319aa012c84042dd8952018c347868b05ba18341d882df1a2a00dc66342dd8cf619c46ec411d8966018c347868b05ba12a40a184eb09da164c32d811d0c1a0ec46cf8d0b006e0b7c3c6870f19ca012c3a14143895212cc02a80630d1e1a2c2418d811aea340433880370c1a0ec416f87851fee12f469d8d13078e014c0a144bd9a6a05bc669448382ee05b466584a90d1e1a2c67086710c1a0f8469d42dd80c635fc16e817719bd0b7627584ed0b26196c08e8dd480ab139c6a8805506da49342c984bd00c6201c3e98ff70f6e344c0318ccf0b26012c386405580c61a4434684831ae214fc16e8d950f1613c4951805485bb14fc3c98d7109060db41b8806300a219dc229868d0d16493453e93ed15062a0453d87d508661e1c6b3825b122a0b7229fc79309060db403180511b8235ec30b826d04e6336c29f8d3d047605ac7f947939ae20fe408e40559a6e01546ba453f8d221a34951405580aa1f2a241cd7109ce0db42418465023a1e2c32d84f10a7e1e4c0318051249a0fe453e47938b2a358229fc36d00c61a4434585610692493481387d50f0e0b7666782dd1aa1139e1b68d5c89070db424184e70a7e37243c5c67b023914fe29f86778c2e180e48e93fa8a7f0db417993ac89cf0144085868f0d22120400a813904e60862241c36d094a120c6b085951ab9120e1b684a90c06129424184bd00c614fc6df8d931b96139c3ea87871a72341a29fc36d095214fc301c65b023a372432e8dd4823b1a2c346811c8a7f12a4241861706da018c29f878b1af514fe28c84bd0592139c3e98ff70f6e14fc3e485c31a3914fe4ad83f912350db619c853f00a2127c301806304ee09b4346836d1fa2075c9248a8314fa15cc51f453f80a2127c3018d6486db16dc6b84063861214fc1b68fb900c619dc21088d08cef19dc189830f1b1919de66c830b19a9018e184836d1f72018c29f8cd71b120c646d186599b62108622984208c07130c875436d8a7e018c184836d07aa0d9c22a88dd08431a2c346842086cf014420f840d06ce36941b244218cfe16dc36f436d8a7e0c2402882730c0614541b692c7277a14fc02883090c0614541b68da500c6107c20683650b6e23721b6c051083e10342108cf906ce16cc1b646038a7e0144206841b0c0600fc7e7460384e6180a210c277084114fe29f80630612014413993f111d600fa29fc06306120144274803f07aa14fc274c67719ae0c3466a43019ffe336418a8da280c7333c180865906120c743e684e900c605dc0b787931f5234da3c9c10b09562c9469a44e989d217be1ea8051007e14fe13993bc89d3196c347868d09d234846cc44e98cc235d2033ccc900b63f32031c2d105e60144348841f04f21054206810b1aa233e4255803f27e63ee41ea819f164a17340fd84ad099a0d241d8879300c637441e18dcf0b8617bc3f6858d2086346a031d3f3095a12ac29f84e900ce164c031453f9f720d240288cf9033e1f543e987df0b1a1f5c28c85950a7d1f5e6ac841505a2042c2068691083e09e425585cd10f63b348218d188f271e4c6a085190b2a1f5c03347cd8cb20bcc184868d090a1f346c6811f89e2364c08f8d9e8f9b0f541e18d0c8cb30c0418d8cce860312fc1808cda897f042c24f8be486030c2412ccd7b00a21a3c136868b0d1a09cc68b84ef1a7a08e40b5822314d219646e284bf0602096432d865f0c3e370c52f84a907c2183212cc16b0d1601445338a6504b20fcc0fd8a5d217a17ac6e146598d1e1a3432c44ef8e8a3eec3ed405180a213bc1848fa91af113be3e68d551a7e333c028817f02c6042c26a8b25094a) (ReplayFast.packedGroup 6 0x3d9467c4091859e022c0484a9f859e12940b24a8f859e09ac0184a8d9816320c5bd8c7b279a31fa545c23f0d6619d43724a89852e24c212ec25d05752a1612b82be94fb10d4498c2811fc5245e13e9150907b0d7c33d8f62859f20f414082cf0c2224c2167c3f5059e245a539c28105323f8a52fcf930f1d23f60f68df2907b20f447e4a4b8eee21f23c2c29908661e124f3c6e506bd1f3e3e78fe105b9256e141861090370de440d8d56887b10f435b42dd85020b7241ec0f91079248615390c8923b0a8c9f348f59c824d2c76a48eb85523de246ece8b038a3b4a468c81b21f11eb636287ac90f71b4426048659ce237fc0b88e9c90bf0a8480e485b886a4c2c7c84813861e3c2a403c6fb0d310d36188834c861b385c1868e1e8ea71d4c8bc47fd9eb64f0a3f6c0b700611fa614b92768fbf1f7c3f48f230cbe3b9a3f4c65d0cc63bb23efceeb1e4a1984790430d861a38aa3ebc0a10fab01ec05f47d3854a44ba3e6d19d23351f2e03d80e48f2713a49f8478d802a09dc0db478b852e4c223c2c2831fc51c3e122827d26723f2a386cc810ef11b5e8d192b48cef0ddc338c28127c519669ee837713cd193e18a8e108c4f1b041af46038f361f02268c2b109a117be7f082ba8b9b4e0c3de458d9a92161e7ad87bd069514fe12682be89f33ce47e544f18bc60a247cf869689df499c7e444ed8bce3d52273c5550d410ee695a91290771135621486d5223513462c081da897f15546b744bd8daa027a25acf4b10f912b63fe866a891f04dc10e448588562172241c1ed242d08ce0f182490c4608ca228c1ed2471113e28285c0884b0a8c89744158f7a3d048ab43c58b260e62171c8151e82347a16ac2a91ff90b4e21f842285a310d414e8fa2859f0b3c16882d305aa0b8c22b844f08a20c2c6d68db108450b3e1678457089e11446cf8d9b1ead0db618d8e1886cf048c9078f58869b0c74707434b886a1122183c42707890bde0f6914e85e7041c084875685c7115422b844f08a236ec6de8f5685bf4d9c40642dd85320aea12cc34d069648020a1c07b2401047e2d981bc823b147428f81da820b3aa49da40678c124512032cfb9012633e2031c37306f231ca029c43d073501460288aab196a138c62f405180a22aa426f8a7a80a313842728c5c8093109436b403798a6316c91e8bbc802b01241fc8015009200dc028803f083e09e420a840d0d16014c171927480a700547fa80498bde005201bc01507ce0f841ea40158092005402d84d5060e3ea200acd51002a00dc0318ccf009212fc6ae859b1a8e1e1c3ea8064806f358401b801500a2369408f8d50806f354402484bf1aba333c0168049002a0dc41b3806309123fbc3c687870e1e1f54033805305ba00dc2c9937680a7019c0298cce80cf012425f8ccf021635746b0816f094a2c94699403785a21a44347810b094a4fe42404015802a00dc0338cdb097e335a033c0371ab200540338da7002a1962033c0371ab212fc1968258806f04746ac8037002a335c348868d19ba133458f4037806e012600a8d54806f04746ac8037090a0cb4033832d09ae018c028826d04e635f40bb804909de08e468d8d4114ae089c082404989aa13446a080491ba104766ac8037090a135c0318595095e3544667924d09d61f6412088f51a21019625a8d32806f00546aa84bf1aba0b44348868f0d1a042c01b84cd0902161c25285af1b9900de085803700aa3514592405580aa34ca01bc0371aa1014e47a8d18806f00dc24482d100c61a4420f8279082a10340858d651ac212bc25284ed100e17342c98602806f018c02887d50f0e35846d28ced006633141a482dd0b6a35c200ac1430d221a3402980150986161c2d58d70802b014c6a8806506960d3400a8051006e36942d38cf4806f3544032834b1ac1005600a836705ba36fc01b869104ee09b434685870166133c0ea403780a21fa4699803700ab05bc66740539aca00541b38d5105e6014c08e806300aa0b746df85990676315a16ec6910d164cba08ec01506ce3544029811d1aa201446d28065023f0d346764065802a0d9c179806300c9047600a83671aa2014c2dd40658676312a029c49f0d221a2c02985611ac201561a5859718e5014e24f80630d221a3c085859300a60d2c1a68d6100a2369402a405398e6312c49084f5090100de6a8801506ce0b2403180510d221a3c345868d021633fc01b8053091e019424f811d069629cc546885f10b62a3c7fc84810f0a12b427c84c3098a13d45458a890b2e149c6e886190f910476032849f00a6123c67f8037002a0d9c03180510216047408f83b105be1e34387906d19b1047e347868b0cfa183208ec6910d1e1034345841b078a36e408e83b3023e2a844328535090213d454f406580a633fc01b801506ce018c028840d0d16106c03284a9078a0bdc25982dd1b720ecc5508a850a6a204a16ed0831f060b7217bcdb51b860d2c1d98a8480cb014c2478cff006e00541b382c900c60144348868f0d161a34085806505ee36d41a58a8d10be216c5478ff91512149c24087850b2e12b42c68dc10f92401c2658d3d1b8a189c81242f780ca014c00a836700a2050c1a5859b1511050e00a8d5880cb014c247852519fe00dc00a80630d1e1a2c2c98065096613ac40987d507620ecc3c385c1210636e433d860c80cb)) (q (ReplayFast.packedGroup 6 0xdc13982a91e9a124c02d806501fa281202dc03701fa016c05b8a0480b70aa40ca82731e9e3d3401b8221092606dc09791e1007611e437780fd03aa49ec02d810518c24b046314221806e0aa40ca909504e6478416281b3043a12841108093012a152c23c822902ca130c9f587e108ae25e2110c0370366087425085d50a4a03c403d82a90ac2047405b80fd24a22872078c03700f60aa40ca909504e63d9c8f082c50daa1b746c584a7203e11e405b809524fa476c50e85d50a4a494201bc2731e9e0aa47a68195058a3d947ac81b50a4a04b454f880724f602840548457006e1b6493386d501e2287c4e89243143503c621a91c30892096c152829d0f7a36845fa403784e63d3c0ca8f5905522a7c93d8ccf1eca06d4252909502ca0b1422b8f4d025a201c66980a90142078401b86c50d922c7c35f842f142e280c078844901ba1ef43f389d6806f06540da812d055209cc7a68a9f100e3d647a7927b01520b147b390951eca12941108cd508ae0284664803705e2281238ac55f0dbd0bc622687bb1e7210d454080f5053a2f5201bc45705e2157c36f83e907f2281401b871501e100de1bc803685e30bc432c8a04999f0aa40ca8f59036a2a7c09682731e9a201c7a7927b01523d942528cd511d61bbc6674cd5825a129415490b111d614742618228844308843a288ea99a70aa40d088eb09a640f250bc9791436274450b824f226933262da8cc8953f06540da82a904e63d942529095198e293c28e8a9f0dde02ac11484c3199f0aa474381951eb2332e79a898085e30cec1f882f0999311641cc839b0abe0fe436f4cc7a03e015c4754cc59d8e2014475486580b2016c0ea417390ca33140b99284998b37bc629c1771cd109ce13980150429060e0c187e110a1005e00b800d01312f9606e82490c460a747a44b25852a4d3a540c26704de4c2a53fc19d219529ee24d876494f328cc35d4a778c8e190405c4a75850643c2532c4330df6455a527c195149d295e0ca8fa1149f07547b28a9f03692926140872505b9291e21f86b6877303441dc4a45836209ea521c6a3080e103c35d8f67046d28fe10e8cf90fed28f699d85fb1f32152405c4a3389963e6428e81448ad30b6c28e85f50ad11d2e02c8fb08443147426680b8808b011486d40c5818a08843a5871f01bd28b61b484911cdd1d06141938e8b2b49543a08d30895f1224257859506a24302167c2cf26f525be167908e92330b3c9cd4807859e481a3c9c2cf21bd179616785e48f0b0b3c83546ef859e4872114c2cf04511aae167909a8ceb0b3c89d463d859e18f22bdc2cf20a1153e16790c688f30b3c23c4237859e08da135c2cf04d50596167816485b70b3c16d44e9859e4572253c2cf0af512061678cf688a70b3c8d84421859e153a20fc2cf235d0c06167914884db0b3c80841df859e401a0c3c2cf1fd1051616786ee81730b3c2404023859e008a02ac2730d1a09b422981871ae219d40a280b90842015426b801503060c047ff891909d1051611c8144830f114c6998d7108a61084139826d047635b46a6801509ae060c02a8661044a299433d8a428173114c21084d7002a061c210845300aa35c420f868d0842114c02a8a830d162a046b8801504da09cc21984490f761ef44088f410172185c11d8a57235a10dc53f8a790cf60f7c10b8a7681731a34210845300aa2a0c21984490f76204405c827704da4a2c35581df147d107e22b8a7a881b10cc40340b98842135c2298015030e01546b882770d1e1a2c1398215148e315c33d860f094206dc5198c53081a02e44b7440d8842135c2298015030e01541398215148e315c6b8867b0d161a3c30784a104ee06dc5198c53094e107c20683651ab2115c05b937914f5114e21084d7002a062c9268a75164a35c42108fa909ae0054345868d04e649340c583011ffe1e4c22989190cf6085c5168c5714a2294c5228785149928b600a82730cf6085c36c8c570d1a28f45278a53123a293248ccbe51ae2114c00a868b0d1a09cc48c84a70b6a085c62b8a5114a628b45268c5308660d748c98a48964b35c42108fa909ae005413b826d04e62c9448c924d0316331418087930b5e16d42538be503b6085c05d8c57145a314c1ae809a998b35c421084d7002a062c926827704da1a34541845714f632062198c5f88924c2c3dd4b25964a3ea462f856d1ae2115c00a82730cf6085c21084d70d161a349268c81148e29445298a4d06023ffc3c98433089216bc5f28d670f7a293c5168f411ea1320633d8c5698bf35c422b8b25002a09cc33d82170842135c13b826d0d1a076c050924d18ae294c9d28a4c964b108426b8015031529de523915714ed05b629b8d6082d305b40b48d2a82db00540b9816d1a49290e00a8273042e315c521416982e605a469a44219aba35c4348868f0d162c9462e84210cfe246463980151a9a34a462b8ccf1ab205c462f4c73859e4e149254c5f948e0c641898d5100d23552592c01504e6085c33c8b2498bb19e49584c57802a315c6958d2d040e33ea62bcd09040a08246804c53802a34a467681a71ac11ee62d88562894f1a3c34584a70f712f9600a8277036a41a43c64b25802a1a3c3458273042a4ac2039c2cf037206dc0398fac81c70b3c156819503da3d3c8f080e3221e4aa4011937525992c7e15592889543) (ReplayFast.packedGroup 6 0xa9c23a8651270a004c154810b015a21c444a88a310a604543108e80815b11b423f86930c1e02b4428886b10aa10ec1468168815b043409f8e88812f4e1400d82a9055603dc056889310e2025c42840ad81ee4e1400d82a9055602b44638031914e00c443740ad80420a3407b93850026006c15480ad112a214c0f18115048e3dec9e240ad81ee02b404bc13f021a025c74640ad81ee4e140568854812f03dc010801300360aa4155829108f611d436c8589012d03de9c2801300360a9c086810b10ea22a442b81151cf639dc33c87e0812f11ec23686930ac603dc04b88bf0a46465a04bc1e3012d03de0c188870ae63b5433c8ed0812f0a243418096815b004c01086830512006c14881e3012f063c3b9880f2789008600d82a9054e0aac01088c7112623c44538031270a21ba018c10d021604fc08a8e668043006c07c82a7055611d423f80210ca220a441682e31089008607c802100360a9c414882d01f2006c1488849104a4f4c07b883e8043006c15488268027004c01080f91091008600d82ab004203e4426402180360aa401080f9104d0086010801b055204340189179009203e405640498ada23d2018c0970d06006c153803101f220b2018c81500360a440f1933f00910086161801a8027175401886d10026008400d86a3085602749e982a9054e0aac148804902da231c47888a71252251414281e3031e43d404280d10e46339c3b6416d812e0a14342816d113a235c491818f0e5505b61428685021605b444c88d3031e43d404280d10e4643dc719416d81ee226c06880851c6903de0f182850d0a063c3b687232569012607c88248063175400d82a9054e0aac148810d021600c402480f7112621cc445887510e2220c219901b0302214207bc5d50062006c07b82c30d4103de018847f00360aac15384750ca20aa4148852501ee23044b188e911460a1434281e3031e1db43918d490d62249c9ea895c81ef175402482a9054e0aac148816d01ee1a8c21481cd086607fc4548621273107fe14285e7113a05a446b41cd918e179c4a240f785560a9c15485d5009205b4148847b08ea043436a86b5039a231c47888a7050a078c1248435031e3a947418ea11a9609940e2822d0e6a03da0e6c6850866073447288a91132355c142818f03fe20520e6c62121f220643aa82e3021a225445f818f11ba0732171c62104923a920b6c95911c222840b688bc8063006c15482a7055610bc2b280310a4a0aac153886d07b6178c463843b05c643ea1edc3db118100c623f82ab054e11d432882a90062254c36e828d10da14dc76688651182258c45181e30876217a36ec967118623bc35888a480630aac15382a90062159436e888f10da208446385e312c521b647485e311511b7623d84750dba0e2c2c885bc90430f6c8d688c087b7178c49a4031806221b444783db126e11fc23a8651104214f4766886512c623a4316894890db21b44b38961235a23ba436d0cf104121962f188c70c4222a2410c93f116515964b38961118623bc452816d850a10ec0b4c18f22e9006e00d886902d205b407e80f908da11fc345860f0d1a042c43288291a5a01546ea81150dbe1594410416d90d211b423f801b0d1605a4307842f1ad105a6434801b0d1611ec23682c50db2158c4a1816925fa060c0b6886c928711ec236868b0ac611fc62e89430d16315c2918d609287315c43948698222042c10a416d82da21a20b4c10d021605a46ae46af8d5e165c2254183821a042c0c1493f8bc6249a45ac93f1bdd006e087811104f603e400d40318062258446185e7128500c601888b50bc223020b3ce771d12059c70047b988f611b4086810b0fc21ee474f493f82d6399a04bc0f9105100c62f185eb127d006e009801b0042025c0184953917e25742f1895e911f254c45e85e312a9219642288490bc620a2012c013021e042c0108025274102be086810b015d1c7612282be8db73d047ad82890e6639fa34dc1e3221919b6336869b1c960c64723469b861e0c4c724466d9bba376c1858dde8acb142497e4523918614dc45f442f911621cc2f1888e881710d421d8c9487df3cf415f42f18a820bc435e84071f310bc61348f990816148a135c57b0e39096e3238a46845309149a642218b021afa0d9c9e9020b0de4503405b93f226344ca8535133100de07c8037221e09cc15491e1032a09c49548479058a086410a812321de09ac432810b01c619b46b5847d00ca016c364897712da188c54b405b84e2016c5348aa71f96188c3988ab910fe1b4455d4065882e10741ec405b8cda105c20e83d9152633a452d403784e60aa48f081951e9a00dc02d81b724ca04bc01d84790dde01940498f6314164b04506406581f206541398f4f006e0aa47a6805b092606dc01d806480b70aa41628037036608740ca90950942016c22180f1020a331c2b2410583660874250869b0b4e1bbc33d86de81e3076c0b281d480b700dc15482c500b603c40d9921081e30aa402d803704e63d3c7a68195036e124c932803b1ec603e4032405b81e20aa41398f4d032a0b1411081b7092604bc02d8cc50db603e4502405b832a08840db812f006e09cc15491e1007611e43778f6701e20b1402d81050dbe281404980bd0602219419d83ef1fb9041615484570589019680b801724f5016e0ca8221036e))) (q (q (ReplayFast.packedGroup 6 0x227421a865b109e221441d84490f761eac16582cd05921b144a683cf26ca185c449483b913a20ec1648879277e36ba449c2cb128e23cc46089211191213e44e8435109e235c48288930809235e427889d086a0f3c442826304be235c7f188cc91af213c44e8435079e2214131825f0f1e1f1c3c088d705920b343dd87ab26ca1f043cb806711ba4bc430b889d059208fc1f888f70fb623841bc8daf0d86241a470c2c7059223dc3ed831f0cc235da46ec25f04c622747f188ae91af0b2c48988f325e2019c464484f913a0b2c44288d301f2213a469c429058e1b1445983c31b390b2e44e82cd05961a142198758918f13cc0a248358852040434f42db85b608fa208c63b22de104441a902d205615f42bc8145214602ba41ac1f5106922e649e83b711711506345885d098217fc20484070a9a1504521823704ce174c35b857d02890ede95a80d10e4e1e941db48c38baa4512460c2cd077122fe7b48243117b07d421048b588521a8a459c6c50d4522b614091e89153021414b8df0914f0ea488e41c183c609240e048a58af20bc2451c64b044111ee359847a91431cc47e543b7858e0b341db489d907624ba12dc57d04b522663618fec9127093412988db00ce22e2442c2cd059610d43ac486987ae36ba430c9470cbf10c416382cd0892218420287bd0cbe4e2a202c2cd0596112443487bb04be10120b6c16d1ebd21e616382cd059636743ac4869859a0b2c2f782630eb113a621484e890c30b3416493651f2a1e3a42bc343015d214e895850c907703ec41d4821807a163a365c6cb05fe4444410483185d60ba400690b8904315f421e47b185d60ba400693ae8773179c1dc4737849a1d221e7c2cd059203741e787b10e6e3f2a40fc5ff2431206609384ff031505ae7738e2b02d63a523eec19503e606dc7b2803b00451f0e3e18eff061e3c3a3e1c31b062a3bca3dcc195030e482495547ad855a46223d3d329172e32842f58cb88f0b0d6c251477f8aae3d923aac2951fc91abe2aa85bc8af70aac215857a8cf31dfc3d3877710220a6421986af14e919ce1588f788c7b14d453a45e5898a19cc28640138026215a070c01301c115ee009875489d3004c3d644a780262062240c013104109ae009826a88ff004c53b447b802628ca23ac0131479038e00980e280e7004c039409180260242167c013059d11b6009891888a7004c2f2442180261e1220fc0130c790c06009857a846f004c11b4247802613a20c3c013094d059e0098480828b004c229411180261082087c013083d043600983008217004c3e141018026061a05cc013028902be00980b88047004c011402590a604da009c10b022208540098861004a224c05740258216043c08688610fc2226401285b1036e16ac2db8593002611ec23a846d020211fc33983f70cf21414367816704a21ee474d8ea31cd23a847418ea5091a045425d85190b86207c43c88850f920dcc3ee907282cf091c00940259132004c086886102161f840b1847508da044428780af0ce619e4128824b042e08fc4544013802603e4434810d10c2042c3f08899115a009433c8861021a042c0578167040a22d2012c8611216095405740139132004c086886102161f840b1847508da009433f850e8027004c418489b88564bba44cc89910c34e1443048998216043492f489584a233323a7c0850e9e35223e6d19b0f9a3c6418d8e269127094412b88c0911f030401786f0911743fc9e44887902244fc48f4883824e35ba43ac42b0d4d14762df851d0b8121ce060804d0dd11bc6026806b0de121c60f9917e864f0c9c181486f8c6a07d411e486d8936126434f486b8182089c06f47b78f6e414c69140e181c20c04887485f855a46d40ca81d502a6217c432886b221e09ea435c2ad236a06540ea815310be219418080e104f52196156868f0d1a3e84348819503aa077c3c685511ee5217e15681f303ea0c0452b4857855a06540ea81530d16215c18080e12591215e34582ad032a443c7e28a568c7310fc31c86c105621aea42ac2530bdd20e613e883890a7005452240f7853a03da276c0d109d90db618b836c90a3140c6d942f18d860bc2426c5a51ef90886158822090930a9c7e0420988564f2a01ac209006909de1348276908b152c824483f802a34a241cc245236d20b614392b690530ac494843af84e20eba413c2672079209624c91128ceb1264884427784ee19d2410c43f1faa29fc53b4819887e29dc35d47ad85561d563628a790f591cd636081028e5711347eb93c88dbb4b0c3bb46c98d8648320eec2ab0d9207722f7c5ef08911ad62af91148ca3024c90a45898d1609ea2b2c2b104f5148e05b81b4839b073443e44f9848a078c9a444b5850247ca217c25719990f6e2d481d887a317a42ef846285c7092c15d4247848e22f4132c2810c21091e07d8838845b0a5c89c41ff8a7e13e43bb41cd8eee3ce440880ac83070a0c12984b51ebd05b67c7878e82d3473c07940f781ba0f42018c281006102b67b7929322f1025e21593d6806310d415d8df10eee1dfc03d8f390f4e03d422580a106e202fa010c77724ed006e95282dc802721a400d82a708da11fc085801300421a4c9c280970c1e00c443a88a910ae045473b4031a70a006c15482ab015a231c0188892815b11b423f80210d26025c307801b0556) (ReplayFast.packedGroup 6 0x1b7c04c81af0b12007c0fc49d185864bfc0c58d8f202a02640d7801f26b526de7d48978936b3d8c36f498d9f4e24624bcc91912ef131c0c44919831224640c0496f8312060424f904092273d9448981b692ab25541ec496788ce04e2430ce851d3505be347854b0f1905ae0b588611c1a05bc7474965842609ea4b1c3d50c9d258602b818892bf06548928f648ac3107420d411d855206547b28959023a15824aec1bd036a152c13785d280930a8c0248d6692b306e425281b48837106c2e8827a92ab0ea42e88813a3fe02ba3e6c7cd1c4e3bec28684c71025254e46d8c20929b1994113866a929710fc8c749498b7e16f42798246928f10fc2a4855b0dde11fc7ea494588123d4a422c0b31089150e0cc8542928727241b989ca927b1acc49e43fd87fa11224a0c2d706d124fe215846c927b211423f45878b0e4ad249dc421090124e61268df0926f10fc360916e914710fc4514935812a2382497cc2d256a2dba494c39705d6388c783830f1ded249e367835e92470f540de4919893e1432489c03b202d243695a8a108bfb15542fe490b985a2dbc7b88c48920b241450a4907a56a26d2482c9c51ee228aa480c9eb136e3dc44f848f7942a283c48e89a891e7268c4f9891d13d923c6122869a91c32384046802291df281c1bb89f48acb1a340ca856491d30a5c9e347c38b6e3a1a3b5c46508d2119c0fc876a8c633bdc7488e110c623b6a23bc4770f8640ea23bc47108ee40ea290c6ef08f101de29080768bd723a45b58c450bd630a2474d02916da17845b1455d85321eec8fd87c68a9715742a580ae91c32384011401d8c9a191400e486190c205aa472c5ff1ec519ee33d82188c0318044b7464f9c420db43278eee8f8707e48ff430d8f860c32470c26d1ff523767d490ed1ef1174e1d485d291b7307487c8baa91b3326487c8bd291af048c8ca48d38aaa3d92467cc45235a2eda466d13323022c7a464c58121211ee618083348da7051c98d46338da6483230ec1550d55180e0a98f68888f1b3c2aa84e70bf617c43dc42f18b020bc48c78407066a18dc31985c7028a428a11bc5fb046d0d5616c84470c060d522e3c23727a10e8606586f908c617641d0861d0b8d11d636085fb08ea4cec210863727a1230606f88b9a06a002a45bc55b0a9202ba26dc4db0a62168a458d2a50a7d22be67785810562141c363900d0d7218cc123489da5861c8a2e7cc37273a2eba11ac2350b9e4a3a449c28701d1223e2349066910b005c80948799eea4d6a439c4ff237121ae7f582950ef229d4292904690d31bd43cc486182ee37d2427c68f1f89001600288728de3001437843d1800a0f422cac0050b29176e00285da90770014967400b800a002a37cc0050df11ba600286e88edf00143b74799800a1e62231c00508c51dc600287708f9300143e446f5800a1bd2376c0050dd91fce16b83b48fdf15b494647eb8f7a1f1c3998ebe85bf0b7c88047e38fce1ef23eec14723a51f463d98f4b0fd51c6612387dc8e171de429f46fb85323ccc6ab46798df63d7a32fc6fb220518be98287bc8a0b14143e84217825e085a2f6c0a1233d173602680a308c33d6c7a08005051e49540748de9018200bc862445f854a1a1479c881124fe1db222ec195055a3d3c79a90950f1a055412342cd9ede0b3491244058daa4a6a1e7c67927550ede2e68cea86c34a5c93b4321a7de03fa166c005111e3cb2165c2a51be21f8c91242c984d237ca163c0050bc601347af9169101a0304066870101be34c4805871e84c71b0c88d425f80f637c2004c7230f76200c69892310895001e0919164800b001444e88850d0624e2002c36107c22274003800504be2212003c89d04c62212002c89d086a11243e3878126fa11741b0845f05961b041e780051202125497888d924da22da002c45d113a10d41b084490f7a0b2c36187a3110a0b1c16683b7076a17540028405115e35cc10e83e707a9001644e843508921ef43d182cd058e0ed42ea83b7000a095c12788af228a2332002c89d086a11243de87a3059a0b1c1da86630f821e5c1b082c9000a241c1f388f706f20c7a002c89d086a11243de87a3059a0b1c1da86630baa0edc3e387810f821e5c1b083c70012001c00282c9092a037c81a870b23920c841f388cf228a22c21e7c3cf11390b2e44e84490f8e1e043de87a305960b1c1668913128e0edc1da88c90baa4514479853f07d2259222fc2cb0d8a24ea22ec361078e227421a82c9110a112443c886904c6097c6d787bd1bae4df41948f5b07aa039c6978007000a360c671886b02e21c848e4436186c22274442825f086a098c32f82cb07e6259446983cf9fc624321b0c89d110a097c21a84490f7a3d6c07387a30f761eac32f869305961184166845f05920d841e793650c2e18bc3f987190fde117495a89471282236436088791b5e08fc1948fa888bb11841638009000a0b3422e80d30bda0ed21b0c2cb113a0b244a688b912961b0442e84c110f236bc19483608cbf227421a82c7059a213c442844904be1ef43e387a30f0220ec430865f1172241449e8495076a230c46d465f913a221412f843508921ef413187c70f021e8c3dd87ab059a0b241e793650c2e197c48088d925e20abc86488b68cbf227416382cd0cbe23041da88cd118622ba430c89d0596244c430894c9077)) (q (ReplayFast.packedGroup 6 0x6542ab81b70f1a00dc36a82a905aa07cc01f80570e8a09ec19d83e1009e240202ccfc9002e00dc00c86d50d9a0aa40ca806500b2213c4bc82471eca01ec1f0890526161c8c6988a0a80b33f2400b8019006e1b3436c82a9032a0f8421a8c5f02e9015e9af927a80333f2400b8195088600dc02b805907d200647e380750dbe1c549908517232201cc4b083e70bc901d621f86a50c96287202cc0171f92015c4bc803705520654221805900ca213c1f486df116e3d9448981b7250e1cec01d92ca80b33f2400b8057006e0aa421f86c50d4a192c6a7843511de46440fa844b126a293c3de807b1eb634c43184057802e3f24221805900ae0fa401b82a9032a1b7c38a80190d163d947e3928700ea3dd420b81f880eb0aa40ca8f650f1a21e4943405780b23f2400b803705520654221839911de0fa436f80750142244c0078fc7110a443c0da80570b1101d6154901f05aa3dcc7ba8165149e421404c40599f92077400b82a9032a110c03a8019023a10748878f81250e0164359411d9f923f1c21f8017006e0aa40ca841b0aca4d4c1d440759f92005c01b86c507c223bc7e4801705520654221842d139a0a748d080a1203e047403a812514360002092c41b05a5026615481951eca1e34986935a80cb000450d910e802f0f8400b40498b8216f427992c50ed6164200fd1210f7900763e18860802f005c00f801d1f920b142aa835f052201942218a0d225e15b41f391ea802f3f2400e8017058a099c03284350f3e0fa40b084490f7a28248d6887f13ad005e0328fc9003a007c04c83e9058a09a498f879f02ea139c870855507b20d7c21a82c502de498413489ef024a06e480b80171f4e01244d486d7133905d65148a15138a07044ec416f8b224c1a00ecfc9003e1b540b7801d0b6210d422487bd208e282a0b0ca2914562854096c28f0cbd00767e4801f0daa1b640b78d8f02c2031c1618065086a05cc926847d025e04b400e84490f7a3d045068a01141244048d689d682df3f2400f86d5013301944828a0b140229944dd401d83da40248ff826d003a4322032cfc924ce007e1f0801f134e10d404c83e900ca0d7c22487bb0f7a20447a08a0709f6355c84b8a290bc2285200fc0991f920aac00f81dd11c225ca04cc4350132269c22487bb1022281c6ab8a0c81333f2400f81dd0d8a02640b083e70a2a3a1a0b0c97d12fe25d414784350cbd05760ba8e7a82a313843324099887e2334352864b099e057404c858b124200344b3414f8ae61092058c3791239007e1f3801e80cb23bc032401f803e110c0d9933680cb269c506891d140d007e05883e7003e3f24221816f00ca0a9c0a7815102c218fc422836482c3104c04a81250316435c4ae4151854e1062032c16f003e110c03281510cfe132486b89b482a301940b7801f0886062c6c781510e2a05840d9839b1d7a281a0b0c6df1ec649741f090e082a33e6c221839b036627a41ef896280cb3f24161816f1f36007c0ee843f0d8a058403281511fa2143433a89ed00f610d422487bd1eb608bc318c893138513ee511917b145505be7e482c30886007c0c08189024e048c318866d08e213ec0b786de8cdb062433f89188c6310fc0c481dd1279007e1f3801e81331dac2c5401f803e19b40a78fc908860e7432c89e91f5218c447b809907d2143204ccfc9003e0a9c24c8099134e185c9458a0c8c6318c40c548f7854e0774325850d09320262336c01f0302062409383e70cd923ce98d900313f119b62f2823e835f3ee449281b6803f0f9c4778443073206bc4f48f9b1f92110c336895511e62094093801f037923ce176914d0c9d19b67cd8fc903ba19fc0c588f30c633ee432741af9f9206240c081270bca3ee4091812511de110c1cc83c7143e06bc48c896f163e23cc1f088f7234e24a433683b30c623be250fc67f0311257e26488b6926b003c442803712bd23867f688cd02d648fc92f476b8332472a38cc2a7109d152e8d68a6287b33e643508429234d07e60ca901903f20ea420e827a87530f641f388dc83ef054c38c8a8f04f507ce0ca8517029207dc0c34019a03e00dc00c86df1ee63dd40b7cf6307c2184a00cc2d5203e0aa400c81531a9e07d40f98935149d0066154901f05aa05bc26780190a960ea43a286b282df065499288e08033407c16a84cf02de00dc15481951eca06dc04a88e124f61d1409c80190d6610743b548e1832a145c0a4842103ef07dc47046b3887e1acc1ec405783f211c47ba88eb00ae343c1f38195124a3ebc327844d0f76470c985829d178925e60aa8978922706544894a1d83a608fa38ac5570e29286e29290848e3307d40aa8718942f4da449042d38d1a0b4a4fcc8b7037127ce55191ad14b927b624c92ba93d7101c82749d1887e1a924dbc1b90b7606649fa498d82ee37f24bcc64d047d0d9636f855f25f20e6c1b2484588321b7c7b1855f25f2104c3268845020125560068125131a062c2648180927b44ac48c4419887e1a943258413024a4be49f59060882708fc49e823c86cb1b7c7b1842b0abe163c1b28f290832104c4db83d90c8a193405790d7266524f60f9814d11c1019621f82c3031606246c7812702c224f40a8806512a906be7cd8978813308fc11e817f220d007e00b80550586263423889b713a2131426184c900ca2c7c9878181228e) (ReplayFast.packedGroup 6 0x325201ac3e91961009e6478871004e1b0401a8165856211d420391850d76160c11b4035806a0fa43608103191a2f3c6449363170a105c098c267243500d636085fb22de18ec81584070fe23e640b2823e804f21c401a8027029a1b4c0984027806a21c40138c9123ea2f3a013cfed052e0a0459f8c91125a323421c82bd0eee1de43be877b1e723d6c3a386ff0dfa40bc07992251e5a028c05280c100f6020c3748739004e094c12b8b8500ef0d9c54a4035852e21c43458035056206540a681bb1be201ec7b2910f12b21a742a48565026210fc290847f0ba2108c7ea8077017e0f9c1ca41bb832a4bac8ea91e100e7235c039414d832a0ac400980b701561fb47b28959109e22dc21081550ce500d64388035026210fc14b8b3f19222f3c29f824d0efa1dec6f887470dfe1bf403d8413170a498c54a84e1027e0534334817b0ada185c08986bf04ce09a40dd821a882707041f08c888263324464681ff179d00d6438803513a20f84936834f0262133c2094035852e0a0459f8c91125a323421c82bd0eee1de43be877b1e723d6c3a386ff0dfa03d407992251e5a028c05280d70106001439c802704a6095c5c292631529009e0cf8027152a13840a6866b038a00d40bd48718a62323a3b5c297269d14c60d68af48a53094c59c4121805604821a7cb4b168a2c6412992b51eba0afa098c9d10ada49b41f08281052a0af43bc877d1eb61bfc9128f2d00f6251c4388131029a293495a8a9c829b13841a741318c960abc4798d4f029a07d4098451b97da259c585412181aa036437686e90e0e1ce403081210a6249ba19fc0d90ed61a220c8c33f0ade14a40c8851a92cf41746a44963810a2ba24b0c301213925761cf83b892ab095c5264947972e0344650493d8132034a013cd4b004e011608381090ed9009e03581631bee009c3b58044911710e40b442898bc60a24445493589da44a487a49298de6002a15cc25705711d4e2b98752902f160419a863721991da626285b884bb3eac525423188760a5c310824d0d0e45640508817103a07643b48781027a097411842e3852a0b8a492c2991be2020c03f82dd14921ddc79c88110b3f48ec2cf489d822a38e2266c4cd05fd20e644e8d488eb71a141cf875b224d18ae1298ccc87a34ad41289086832702149348d4880df0a0c0df82450e3a07343bb813d1e72117c41c8f6f00de18ac0c983d092274bb497941258d860492480c28722e923de18086be8b3f4a847b7891f0182029431088c0869f167c1a78f6091631884458474b8d4e4a7c95544cd8e9613347d481d8895b138425641b18362483a470c0c10b2923462f182530f5121b660380f7181d1ee627e80ae83a71b0c45281d30ee711943b9408d8c860c040a2808c8ee715f413545f188661c8c7ad872d10221ef440791792572112a23bc68505464a2c3b986250c521dc2136c8a52236139c2fd8237080e2342092c8a50b02463c3dc84070a9a21b42dc4049a05a09b41804011a5ae139c2f88447244e446c20784070aaa1a2c092926b0b82488c98f8049098609a40088476839f06dc0e786a691a317c435b88cd8afa02ba136c4a9093609b2457c6c70b0222bc8f79204915b3f2c56942ab85561f7494d44178d1a1b042ff84c10bf6152420b410d8d1a0ac48f0819509a244c405480e1021a0df43c94883a21e3d3a3b8c6f30ee121e634580e290c335244c44845a73a187c5da47c38b7e16ec2aa86e0883f107c13cc27901c51e367f688a30dcd0b1616284948da30de45fb45398da2458a163cf5f10063ce495082c71edd0e5e1cb85be835b14e40d6477f8252062a130c10f043506b613f934f04c206b2027c04f14151dae37487048e3702a438ac0ab00451b667d580088da70ac421f91850b06129c35d86410b0a1a2c0ca8521116e220c98e4521856206548f08521081e00048878525011e06dc3538479025e17dc2104521856206544a38f65036e023c09785208d5f1b0c4a5408991a6004c0478089015621c401146a5802602dc4694009851e002233ad30b227919b614d813f268906b66a48085035918fe1b989e88c630a3432f45ef9f6e1e622f2ca2b0f6a266a2c4c55120fd09b60de80bd0b8104c608688b7037206f40cc826d026202ba2b4cd4915c115061b9837718d1145e6a4899489f7043c88e44af9a92263a234c29d115900962528024846f1b0411b444f855a1b4a223d227088d0bc636082f0884b005c501441d8d821502208c6c30821106e0ca873a883319bc53d44178d82290a209c45715150f7e14b91e6806700cc25743a9894215a21b2cc5106f2321a16ac5550d4d0b4e627837919090b1679890f885871b0c45281d3021e1024350854d028a11fc88e41f9850217ba0fbcc0506e62fe20f9cd4915c5074e08786a282eb306c1bb8c0482c3352457841398a6a4d0a092c6cf0d5d047604180c10de1026638d800a812b0a5493b408d8c0e1a8203ac391089d01ce0868f5880cb10cc4684059940e269c2b98a0c80af15cc60d404fa19e263a00cc9fb01d1005e7e4801705520b147e480170552065400c86cd00b21dfc2ab808d0f1a06dc94385ab009e015c16a901312c23a1c6654057832a07da027c77f032a0aa494385ab0b5e02542ab81b70f1a00dc36c804f1f8e074c0c48139007e11a44f581f8809f16ac2d7877f012a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10ac324847b037629fc35385d5020219ac2708a9c84b7051c9b0847b03b1073e15a802704b610ac0e792e71709096e15a80270856073c12d8b84858710e4646425b852e0a0415b87791eb64ad43bb8f39191a322421c902f01e6035c12d80cd125a09741f882c30a2a014474e42c3809a058c2098df684bb028c59f425b852e1c9415b42378d8248b4229846f0b0a171a118d3471709086e3bb8f39191a3f2c5e7420d89f225545cb41cf855e1b0431d921910de40ac16d8f988377151c2ac83008207102c13f86fb192901de2ac893e80eb009c01a804900c201d45a58b2116324ecc5a280f7168e04c44588b4c80eb01d464a8c910d0a0a5c0848bcf049a249203ac5550d86229488d84e7080e2e14087857d0ed21ada030c0610aaa2e1464a8c9105024b540dd922504ae01ec03b4061811a2e12024c035004e155402486cf020601d427385d507d201820b7c229179d018664492b50e4e1e9462a8c8d05b20e7c1da4049806a009c024806109ce175488d842902de2fa41148ca082df32240e08bce80c307ec02492eb006a018401341398ebe1d5c0c681ce80c31b0c852827d0aaa37c443e807b0eee1de40de81b91eb61d7c089818d256a0184342845f02122c844928be880c32fb465293150852175416a4049804e00d409c911b085207ec273855507b20a5c024820d02de32940308aae8093446c21481fb09ce43842aa804882df07ec87085d51032184c2e4902d194a05bc06892b518c61c9c16c87a5077904e601380350aaa04e4106c27d25ce06ee14b8df110fa01ec3bb82c9037104e63618c94806b009c09c81bb03a200d457a420b84ce079e13781f101e100d61788035010a0b2c5e740358a3600d20e8c1bb004e04e40e8876b15b22b345838281049a079c585843b0fde08c20f3c6af0d862bfc04f80f715f9074e1658b5483a307ec97581d315b22c1c0f38b0b04fa44dc11881d10399079e357823315fd074e0fd92eb115102e64528335231e101c05c41bb804e04e40dd9229170a2bd40e2812510720a5c44a8aae838b141c8dc41bb804e04e41408297037606b441c8acd160e3e5c0c98257146906b60df81ad11022c1c1298738835b0a5c0d68d49112a1c8c5558f3925b906ee0928297161632ec0dd8b9b1f2e10bc55741bb961606b614b862a83271b7415d4139804e04e40c98b4d158a0a649a74193964a2bd2062c68510221db448f8619018904e636181ad02722c8456281931632107404f813116962d1407b8b4683272c84852824503c6021413f8d49112a1c8c3938a411e721d847e58b4707c22d1411b80d11696082c089916482732bd40d690a5031e09fc45286c302721074666874f0326475429281130d42062c27b810e827309fc6668193022604e20d6c8a50d863fb4208808d0ee606dc0dd81ad168e2d2c58c8935168906ee5668b0715fe257457e41ad811a10440d641b7914a1b0c41a81010a9a25840a241ad970a0a549738ccc82631b0c0984139a55e4594975413184b60b0a046c8a50d86074c8168649011904761d993da82330ac43ee4027804e31c2037c83b08c6176c0f3820c804f30640138119036e04740cf81950272253c65b813105064c645f382cb23fa01ec34c90971eb214b40378b94827304740df829902720a040e290e91f5618f42904139823a06540df9319038a04e440a8731123e4a841138bce82730a047ad8f4101d204e403d8beb1eb24d620bcd15500e5047610d82990375046660c80270a62046408e813185022aa414c934f160a04c40bc8be7247a1bba0bcc131083e09741288b94826332d435f825704ba2f9a08ec281037e0a6408e819502f206b40e292af057a1ddc098930a838b0a0414c868505ba1de41798738835b0a647d590e882f306fc08e828105321a140bc91d502121ce20bcc68b0026097405587ed09f23d3c5c2411d835a28d4440873904ae09441258b07159a48a456c4119823a253c5a4800b1551018614083d080170a0421d82990d0a0af496a87770ef21df49128f2d1e7220443a3807f01064a8407a9179123e030402680050aee15d40e181c50dea002c382875708be17143cc86f3023209440bd817909ba018208ec29908760a0415e86fb0eee1de444f8f391eb64a8407a9225023a3cb2298c0270a6206da377c3e919551afe21d86bf196914c629886ef0fe211d40df8bcf247a2e4414082990d0a1c7412281e30ef21ce408387568fe317fc8df473988760a0414c82dd1be20f7c52487770106030479c870b8de203d2063c0c700e51bbe14084750876324435f8bce82130a04083810912a2237c3ab870a8a630a642988b05010a10ec9e187231e7203d405092db05962f9a35fc231049a1fba0dbc027191e06dc59f42c984de0b2223cc2810df506de140843b0df505963608164825f06540db8f6505621a348f0812f08f216142c186ef081e11b234ec28725c103ae14380eb0bce4ab22fdcc2f01d644a4276421783da1924180810f042d11d60a392d308ea106a2e8c7a7231514865f5824b155913e69ae8253155511d605580a9261e008a11bc2371f1203aa039c19500e508de068823688e70abc8644423863e012c209441784a61fe2209c6ed08e5071e79c81c6846f179c27c40279832009c64782970c7a324a10dcb05219e32da0ddcc9322722bd2013cc19004e) (ReplayFast.packedGroup 6 0x25c08080ef160e2b3457486c916164bcc17387791eb608aa080cae903a22bca04bcb8501f2025c08b8101176230e411990aa822f04049758097022e2fa423483e11959045e04b810101de045c975812500360f845ef41258d922fb40ff91f6822f0e840e88c7f04664caa080c0ef012e06dc1428429022e040461c8b4b197606b463f8553071a04ec10681cd02a644b40484101822e025c21480ef041e2cb40808553071a04ec0f2812509224c9a0f2c4290d3e16f430285f5030d0496537838d0aa610a489680910156054c3f085ab03b104060f2820f022e2cb404b8c0b010a0404537935d0249084605491b2824b084453786151bc238f41f88124842329bc08a8e68820310ec0808d48841f079408b80ef012e10a41078553071a094c142843b05ba006c94687770c2e15b479c912d1ede02440508603167d083e0778097036e07441f08a8c83cb045c0778097036e0a142148c3d169a0d3c14b8253055a154c1c6813b155e045415b87770ef23ce43a6840b01ea0284896809102a602fc0ea807b242504ee1c6814725a646e40c0809109fe003409d411799224b8c04b8117183104962728bfa822f03bc0db8c950d0a0a840c7821f050a3d1496887770ef23ce43b682f303ca3dbc3fe92a1014a028c04088c0812f03e404b40eb83c603aa04bcb85050a025c9758117024a30e46128c3d1762179c06881e30c42083c915875c824b045c04b92eb024a32ec4a38a48824b04940d4d2f312261de49828bd6824b2fb40e08ca4822f025c97580ef0d86045c0928c39184a2cb45d8894b03c6086c6174125822e025c07781250d5e0bc4590412581de1b240e883b2822f0a1404b92eb01de063c08b8c39184a2ec42f380d1053a078c10780eb0eba1d8c03d89630eda1dd460584030776154c1c68940822f4bac1de4097970a025c0778125022e30e46128b2d187a10ec10892b514de04060808722822f0a1414b81a9022e2d2c4a3843b27721c8c7ad81010ef2083415b41178352094c08b82dc835332ec6528b4d04a6179c108932d155e07843fd41258d8604947f68b4b168a25745a3410b86d2042c11e4097812e0ed460c828525aa06a21dac2a1050a30f465d8ca504a64c0a04bc1bf01de1b0c45282af1fda1dcc1da8553071a025c1e8807b07fe30e42fd8c2487ff4b9c1de43d1a2860da408586ba877b4b443bc8f5b03510ed61d98049187230944b185fa876731fc63c895d18f50e865d881d117910d3e61e81d119050bc65a581c1168906de36188a50ee606da080c2a51e7220447b780a1233248849b0409181220402173cacd160e4f3457f42db83da4e7c2878ec7098a2122108c5e701a24ad47c4821081df03e4077425d871202fa077c0ef1831040e08188b50a8e15642fa842104d503be0778c8e84570f848dd40ef81de2bd20e7c1ed039e086210dc4ed0e061a720e4c751039204f49c84103a01e22d441a86050b0a09aa080c36906d60b9c1a2802281df03bc2058297043649dc3bc8f5b0eee204479c8103020206fc14080f501e6097434286ad05e6185c1f090bb19122f3c06a80e7045603a212ec29701de49dc3bb8f3901ea03cc3bc8f5b020604040df828112ae0f8465280e701d208c6060822b819e1bc210dc22b0207040407782970436040c93b87771e72204411886ad0c2e42ec646923d179d08c66588fcb17da0ab40f690bb246e08640aa85ff20f1086e21d92e4820704040778297056a009c08180a10435040e5c28297020649dc6468779279a3d6c64883f30351040e5c28231052e0ad493b87790ef63d6c37e92b5194a4b6c557825107e61b9416d8102846332c45cd870f17d9040e2158cbb0cd61754351410181de040c59f40ef82020ad401380ef0462090e12185470ab224ec23f85f7114d090e21586a7201e24fc3038585090108c614082310c720a5c15a92eb03d20ada118c42b13a2192c2c18585045607b4087846d0ba6156449d422b852e49dc0f4c7791eb60f840d441bb819623020d4cb85256a3222077c101052e0ad4013842b050206ec077885d170a08c415b8735022f1de49828c8881df0a5c07792770eee2f3c0d48b3e81df32448ee829724ee1de43bd86fd0efa1d1c3bb8bcf167e0f846448f5b01ce032c06787511e72097449680a50df208ac07983ff01de07a41218a9509c219b409f856f0ae205ec08b84628487058c2098de48457063c7ad80e70196033c3a8892d04862a54270866d027e19a42b7857102f608ac08b83a08487058c2098cd107ce1db462a822b25e906ee080893724da0a5c93b87770ea227442b6864b07c20d3c0c792bf0391040608081ba84373cec07a41c79e7603ca0ddc297043649da0d4c18f038d040615a8027050204048a28609213e044c0f68401103e0abc14b842b219211ec0dd83010686432c0c692770ef21d341fd81a900f643f20e7d0bb0c0e090a080c2b5004e073c11b810105e2083615a820c85e3051c8c881890302127c1214101852e0a0415b87771e72096c05081011709096e8178c8c82030a5c14082b70ef61bf43be87470ef23d6c15a8027039e096c0808c8c84b710ac12d8237055e2aac95a81151942082416d817b027a22fc121c42b08f629fc18041018856096c157895d02022a5427081150cd605ec2ea813d10ea3da4121855911790b6e1f880508203)) (q (ReplayFast.packedGroup 6 0x1ef406c8f5b08c201ac6984261886a103422487bb0f7a117c7ad81a31a6108c614b84350f761ef479c8f5b096a3cac07a82312449083e042837306a90496130820f024a03e41428ac7084a10d422487bb0f7a3ce443f8fcb03da2c8a092c26101f2083c1368125084909b6107826d086a11243dd87bd1e7221fc0f683e113550a1614684350d0611243de8f5b1e8221fc074869903c207b40d1899f053a1d5a136c43504da04b4561426d886a0a3432f8b3c84c32ca44ad820e84bf469412ec04d11c2039a107c229168603e492d825d086a11243dd8f391366083c4d5425da4b62d041f080f9086a11243de8f5b0f763ce41e3801713660a948d693991ede4a8430b804d12422c7444b81bb157907a621a8f39253a3cac07a8df1149203540f4425b805e24f2115c1e502dd06ee14593c300fa039c01781ba845310d45448b28806b498c8df91471b1e00d42fb895e8437024c05f420f854e23f20f4c02f0de1072e2158538828305040e54041843a01041e183aa83cb1b0c04f41e382564e320e9c42d075d074642285ce839b188c4ec41ad8c3e18b44ea41a99e823d6c1478d310d3201ec2928a3e832f0a8c342818f05161e3c897928b081a1eec3de87c70aea18b429d876d1eb60bcc23b80c301cd064e0498557275219420b7c609013e1ca4372413b8c3e4e6209cc62d086e1ebc42c4125803e1e3a091c38d0aae49aa03ac6490c86044403a410b8d8e16042df40ef852e3fac3bb87791e7203d42e680f281d7006c649407586d23f0c172885680c31e9c77540499d463a5c7298e451d321edc7524035a4b2048c7cc86a109264414203840f0bee47fc35e86bb099602ba013c68b00263d3c05580e08037006c01a86a9004e155402480931ec6194488b838d1eca09a40cc90b500c24ecc90f810f07aa13d485489b70ada133c7e080bf1d0e02841f38a6122e62a92030c027003601242aa838d0126445c0cb818d1eca4f544938035017e02846c3806125d601d461c8b6701de2ec203ac2dd25321dda030c2691431012607c8c190036009c024806110f2482c91391d511a601ec09c40619832018400d80270092489c01a807518fe22c45e44061804e006c024922703f60182024cc1901d62e1400d8027088e012463840eb8036009c2aa80350d0a042c469807b0d4a4bac0758429027230e45b38bb10c420a1c14f81e3024a247a09cd311006903ae00d810b004e1a9497588d300f612fc08980eb006a074c01a827d035232845f481e31ed9049609c88148217306403a8c70811310a42fa82d4804f006c013883d0111009e07c8026820310a43a540ef88762402013c0350d52006c4f38026806b00d408040eb98722ec461292eb01d62d9a04bc1bd037212a41348656811303e40134035806a006c04b808911ca157c7b1835f1fbe17543608ca502de2e6a044c2b50036009c3679227088e09b40444097806a025c0928c910036024c2af8f6501de2cfa084c005218503be00d80930abe3d8c2ea80ef243e47545e782bf0ef6323c54a86fd27b503be00d82b51ec6175407792eb03d20afa04bc035052e0ad400d8027012e32ec6418bed00ea093412f88d2812f0ad4013801b0d86139c88d85d5080e10a48c7807518fe2f2463c80f7045231ec0988b7a806b00d400d809706be1b0464a4097856a006c0139227088e1044044cb9b0092320a01acc910036196c04b80890126157c7b1835f006a445c1c6826f04d2066492b810a806b0ad400d86e5029a274493683e10069022615a801b004e022408488991905025e32d8097024a006c1af865b056a1b940a68f630baa157c0498193169206b490f813b148106b65a4829701260a0458c825310fa1ddc3bd8f390dfa096c33580a109be097459a419380363d8c2ea855f012603bc90f8c8f152a04ee5428257095903be16180930502323c5c28253082e0fbc3bd80a10dfa19ac26f825d18a9025e15a8027012e03bc084c2b500e903be352801a812f320c0db808d07662dea01ad1a721c2162a00dcaf501de00d49ea8c1900360f1c09d80ef012e00d4215855327b24a7c0d68109194222c45eb410982760a2c0e686850532025c01a842b01de154c9ec810903a2064c5a541cd812e03bc01a87290bee181c215855327b20e340c38a7f0b7624fc27b84c923aa07320c9c0ef012e00d409d8685053210ac2a993d90212074414587290bee181c1c688b103262c8415c818714c229fc63985ba83a30a2c0c780950eee117c0c941ad81de025c01a8553253e32240778097006a083c10f83c7027607940d681d0841f1ca42fb86070aa6061c4bc8a7f127d079614c828b113e0af40c9c28b0eee1de479c8f5b1ede4a8491280e7009a020403e81ba803704ec14c80ef012e00d4215855327b2006c5ef9279123d006e09d829901de025c01a842b0aa64f6494f81931942327c30f91270036207412b8781153a02547cb8b44832703bc04b803503260746215855327b232420c9c13b08760a6414580ef012e00d439485d5071a154c0d681d1168e3e5c0c98257154907461cf91270eb6205419e87a30fe64e5a0d6c29905161a140c7809525aa1ddc3bc91df01ce3ce440882f3010201f42cf413b81de00d4092c6c91929045e4138260820303e460c409781de025c01a86cf241900d607c8c1901f200d4638409781f2) (ReplayFast.packedGroup 6 0x1eec3de8f3910fe3f2c4eb415fa5360aa40e9815f21a616ac91a851282bf015494d82a902e63a1c23e827b04260d1c2bf85af02be4eec3c484ed0f763ce440884dd0c9e3f2c4e44347a19a13e40ed41d388921eec9858a9a82af3f2494d86d50552145c277815707ce0d1c86985ab0a26074c9b9911e868f0aa494d86d5068e05cc7438cf9070e09bc88f928308834dcc006815e870f074c2bf85af0b4e057c9dd836909da1eec3de930b18ee3d042f24347886a2a6422487bb0f7a2a6c8c6930a83a743340ed846526e6003c24741579f92110c94d86d50a2e13bc21a8a0307f6110422487bb0f7a204428d81570b5613d44139283001a003c0af81d882af4a6c36a82a907763a1c926847d070e16bc0ab826f0336067488f8401068e172a0abc27b219a076c0e981571f19146e2608f41153244044f94517855a07b485d915f204605548a2909f0802172400a84fb951e1aaa216c3c308590d3e4f0834f13c513e600790b689db113431f89f489bb283421b8942899709bc33d441182fe1042260ca29086e2f42112c65308860fc41cd82251e3a1d141ff44af982610dc5d4449389263a6a0b0c161182512b63c7839f211512a643089da8927263475d4481946228bc29f8a368793260487c896c844b194c78e8e931dca08941a043a391de41ea1a0cbd10c3e2762055c68d0562478404980ab221e1592055c195012601e41be81b912b202ac011407188921eec79c87bd054a44bc9cc8f6f25420bcc28c84b70c4a0f243b7875900e20d02172c581084e10fc7ea86410c8e0444807847f0c160b941d1447b896e3d0484b85c308ef3d04341828f1a3e425c179876d091a14643b843ad86f227c21aac28f06a9079e1bc844a81cb4464569408ba34a039203cc19b01520d140458078815702ac0f341498312062c0a48a8f0efe062401188070f26052c82d8277075a13ea236cb0f15b646b45864453956a152c558407788ca119c03b4049861211b402484530796380a236ce991bf605dc75a44539caa394c6f1833902ee395a217c97d09be25ea216ccf90439105e36084c088273c8c78783cb1cc50576764815d1c0910460ec81d5098609da207d11f24f5078e13781e304ed10362a987290856181c2fb818714fe16ec27b846c880705ac859925e87ff39841e58f0a877b3d6c1de43ef84de07c421081d687a3055483c43bd9a624f0c4cc43bb9d0e05cc3a28cf906750ed61c685530e52181c2fb818714fe07642dd84c9021d0df60ca837c87671b1404f43ab98020de4620411d823a013c02cc0f91405013e08e8059075603e411483b3002e013a1d9c01707d204c421a83b30b1a265c94591ad0c2e24844c343b3933646946a443ab80b210d41d5811c80b70d2402d8f5b1e82352468f8998875703e400b83ab234a145a1d5cceb0f7a3d6c2574059823a03e402c811d13ea0f841f493d50755016608e80f900b227d20eec25d01e5016608e8059087e15ec0ee83e10757282c500828f086a197c50443558be2039a02cca0d00b21f4a16ec7e50f6505be2de85bf09e6044208ec229023a305c1f4816e84bf097c60f42c997ba22c4654416f85ba0f840b7425fa19e2b8a12cc28f086a470c12f937c82df05bc11480350592307421a812d0d060a8421a91c326fa11243de8f5b051e0964179825c825b04b460342c9983a30141aa8c1f0aaa04c460a843508921ef47ad87bb10223ce415091c3014623ec61088db027e0b242cf87cb03710d5621a84490f7a3d6c0f9434f931218c44ef4259a20220243d285e1051e0b7c32f825922150a1621a828f0892098414287bc82df08a408e8c1707d2099401a8229075605bc1f0834e82df0a8421a844302de305422491c326fa1eec3de80a510223d6c60e88fb184243e448f88db0c2e06ec864835515c50eae01a83e107550ebe1508435238611249be87bd183e23ec7ad89fb04b90eae098834f875610941c683e7069d0eae21a83a1983a307c60a863115c50d56134911708490d3e0c9842485e3164426185c0806b00d41788228806b0fa401a433f8a6e0a343a9433d812606f201ac229006a0bc608e8c1685cf0a8421a937d2386112402680a30f7a3d041734035845200d408e82f0864708b407742f1983608a4150843526fa470c224804d01460bc43de42fd8a2a3bfa178cf41183e23ec173c7b308c100d6114811d00690b7608e822882fb24ac49e411d854229f201acc1b0452047401a8228827f020c06780e482430ddc3684035886a11243e086ff0e8e1ef47ad82a12386028c0a7937d180a307447d8c21076e07cc9368035175629b412784e1027e05ec090817c823b10d422487c10dfe307408e8c15253e0f742928bf909be0de42d1411d829e308421a84490f7e1bf43e086ff0f2e1ef47ad82a12386028c9be804d24da2eac16e80cf023a0de41f38bf8823b23ec06a86f90f2a0f9c26c8bf905fa137c191831f023a0cfa16ec0e701ca0a2c03d8ae30abe3d8c90f85d527b629b216ac27f0c210ade21a823108910a7e8d692a11ede01340dd42859eb606ea114cb17041f049411482b7041e0a1407c8425054a48f49cc861712422c6a142c0f91365083e560820f01f20a12107cb4301f221ec0e5852507f20a7c21a8983134a083c4d142b784524c8c092429f93624f4c4d4426d853a10d4224937d2386))) (q (q (ReplayFast.packedGroup 6 0x1eec4088f39144a210402d829e82a310d422487bd1eb6446406593c301021eec79c8167037e05440b980f9188e242411241739452210c1124151886a11243dd8167019e071407c8151039e05cc0f682ad1be630820e7c43508921eec79c829d1f96074a0a8c0f9086a11243df86fd037e0f1c0e781bb05220a945dc82db2176451453886170baa05420ddc43508921ef47ad828b23864df402681bb077624420e7c43508921ef47ad911901964f0c04087bb10220a7487c91c326fa244437841c5886a11243dd8811001e071450180f727923e5c4ec41c5886a11243de8f5b278602046a491190f763ce40df81c51f2e08d20e2c43508921ef47ad911901964f0c04087bb10220a7487c91c326fa212c378416785aa033c0b381c501f210d422487bd1eb635246038243039e308c0ab8bac838b04b44ef41678562033c0b386c10bfe217420b8fdb080e1af421084a50439059e21a84490f7a3d6c3dd8f39019e059c07c81c5046e4e2461981cf1f962ed211bc7bd1eb635243df86fd01f20ac416f8285053a08dc07c829d04c10b7e6068c31039e03dc5d942858f7a3d6c6a487bf0dfa03e415881d301ee08dc130c1cf175508de5d4914521923e5c2ea861702a229aa0e9c7bb1e7210d407980f50f7a3d6c88c80cb278602040df89030de107163de8f5b2232032c9e180811a921eec79c816701f210d40df926d04862ea447c829d0e1603ca0b3c435234a0ac46a481c50d8217fc42e8237082e3f6c10e840713b612940b341c5825a12a44f08243039e280c07b89c6825b1b1494d40cf819e074c0e2812d037e07ec109828f086a098407c8af115ca46a4782865f123e2bb430b90bb15a63f2c1f48ae684c326444c4865f27de265a067c265038a0a3c0e98435025a06fc14280f915e22bac43b8ae50be20d5478280e9019e0982142c12d131d0986065822483a7071409681d303f6499c0df8213051e10d45728f050cbe2bb44649167046322b457341d384ca074a109c297051e1a0c21a844926d64df43de8f5b05e608c412e41d3838a0a3c21a812d08921ef47a086970baa084c07c81d315d621dc13682de84272654411826d228a261a0e2c12d133203e457789fb0c21068e2c086c70b7904b61a3843508921ef47a08f5b0f763ce40fd828b278644646a4807b07324f1434c85d50a4a068c308821301f204b410e911f050a09840e282a5273244bc95080c108f507166098bb9071a071494a4321886a11243de87bb26fa470c179876d009a24a2130c28b086a112430887bb1e720984167cfcb07d230da142c2b10b021b1c8b39209102d04b6145843508921ef47ad8611278601ec6a48443025a1b8472c8e05008e0a1447f8c2d054a0962142c28b086a11243de8f5b1e821a6430893c5091a1a0c6a491031212311c0388284825b10d422487bd1e821a6429287bb1e721604190827b025a197c14e838d201e2eb48a185bb06d2127416743218b02303c1c6900f228616ec1b48221093a0c0423f938684270a2c21a84490f7a3d041cc8611278a17541a387bb08860c8421a82130552499c88f930b1452197c50a43bb8d0a0bca1a3c347073310d422487c70f021ef47ad87bb1e7206fc9e1911901020e64509884701961fa44f1822514560eec00782ab13ae0a749be86f123850eee15492d887330b5407c8c1e868f10d422487bd1e820a343d98611068e0e1e50780f9184d0d1e146843508921ef47ad8f410d32184488c93c303464f142ea87b30f763ce40fd910301960d1c07c8c3f070e310c1529399225e098423d438781f20fa46188fcb09062eca1a3c683228a21fc8f189d28683452c6f98b1485bf120c56942db828e48da13dc43508921ef4341828f0cbe0bcc12c4235837e273c41589cb0196090c4ec8225a5421bc47b74213886a0d3a0e9cae522022bb20b9cbb903a21cfa0abc29d26fd04de154868b03da457c8a2909f05b610042fb8e87151e187201dd1d90b71003e22180ff02ae00ec8698ec7100a0aa40ec81d704de003c94140498ad22f2a01dc03b02ae012422181d28077055c28b803b088603fc024925b07ce0aa41dd8a0302e60e643c780770f761efc09b88110dfa003400784c1081e175402d84e127b60d04332405ba7922892024c517009210d422487bb10220f244be4049888603fc92d803b8a2e055c22180490dbe00ec1f08a0307e20f840d982248077110c0ab80490dbe145c109803b07ce14541cd81b31e32389c0bb8ee48077055c28b80490426110c36f8a0307f610d422487bb0f7a3ce411a90d30a1e0ce419b8ec708de100c92f856300760da402d8fcb139508d63298a030426110c36f816b0e8a104c21a84490f7a3d043dd88111e72194c50184430dbe13043ef84e10baa11b49e28fcb17a5084e21a845308921ef47a089690f6625fa0afc3e114050126221851702ae01241f083f1140614540af81d3873606cc249415f886211243dd87bd1e723d040af40499f92110c154815703a601241f3839b0366124c54c8a9105be25f20e9d0d30a1e3b1c23883ef23ad01260ab8517140610c422487bb1e721ef47a0815f08860fec346817308fa0eec7438cf906e20cb40e9826f042608d402441d3a506110410c415f9f96299c53187b3145d055e27785171f924a6c36a815707c20fc42168435140613340af826f0f1e) (ReplayFast.packedGroup 6 0x4b0c7ad8c4901d2352403d8c11071a01d411083a50476450c0aa8110814f003c07c8ae28123003c03b80f9086a016405680cf014e0314007843501220162053c0f9088608ac0f284490f761ef44088f5b1a9212bc604409f80b2003c07c80a9014e01dc21a80ad013e0314048c449219e0a2c07c83b103f61eec3de8f391eb63d0407480e70d2e1a64040807d0baa1494083911f054a0a745d48bb9084e0e3489883a70121031661a8157176d027e054868b013e4a7c0f288630b4e16c42a6865304ce08440a440a787c2033a03bc05903f6031403b80df00ce045c1d881bf014d04ae12b8ab2822f10d40fd83b108920a043dd87bd0f8e3ce47ad87811e56045c15f8b1104ae28e208bc297086a032c7f340df80ee0a5c05680c5001e03e421a8361086a11243dd87c71e721e0424080df26da0afa03bc4350892016400780f9018a02b403b81ed00ce045c3de8f41183e4f143d985d50f6a06a4606411795de2b9c3c7887f0f7901de056800f01f210d40678077001e03e402c80ad019e031421a84490f821bfc3de8f5b0f763ce494f8525086a0ec40fd828b01d2039c040807d020e0a7452a8bb3176a448c1f88379174d041e07a80f3009a030406987170dd2232c06e890281973ce434180f5008a0972062c1fb00b2003c07c81bf088602b406580a9020e0b5421a84490f8e1e0410980c4815307b40a392d322be4d5401180a903361cea083c435019e01de03b844881e31e3c61a40778f761ef403b8f391e8203c43d98bb31f9630c2078cc3501ba2eda067cad302ae2b9a065c0f90c12027c94f88632066087488f86e504ce07c40f7812b084203c41088714818b2c4429f8ade80ef10d43dd87bd1e723d0479580f3053a2ecc5db87b315a5003e02c83f308863ef40568a03001e1e3a024c17f03ad003e065800f0f761ef479c8f41015a280c7e58f97138e003c062804900b2499c03b8a2b278a17548a289d8815b0f8402c40778552204479c930b015a052c03b40cb886a11243dd88110092031400781fb00b23e5c06580cf24ce2622067c7bd1eb61eec79c843507622b5c14e810701e603d444480ce820f1ef47ad87bb10223ce421a829d21f203cc07a8891019f013406a859481972bbc5888adf24ce4e9a062c34b08863ef40078f97018a1eec79c87bd009201640658fcb02bd032e7a089d70f66274a062c00f0092110c4c4929b018a0aac36f40c58f763ce402c83e114063f2c4c3407783c617e488f404980b2110c03b8049097a03fa03bd3d301fd012602c8435088601dc7de800f00b2182410e911f10c6099c0f8812b07c2280c033929f0f763ce47e580490a8e02bc0a592e9018a2762024c05907c2280c3dd8f391f961ef47ad8609223e218c1338067009203161d98baa80934c2c024407788960fc40d9405b82ae2ee202cc43500b6033c02c807707d248a420e81610c2e11243dd8f391022247c5818fcb15c101de02c805b019e101421a84490f763ce403b86af011a2a241184077886a11243e387810f7a3d6c3dd8f3903f610140658107052e0a049b58f2b1e5a489415f812d009a0304017806b018a01dc570813b15b9041e5768af115ce0a9409d40cb886a11243e387810f7a3d6c3dd8f3903f610141e3811701960a5c140936b1e563cb491282bf025a0134060802f00d60312065d3c115d9016621a84490f8e1e043c580cf019648a421a84490f76016c083805915a603e44c340599e723f2c02c8ae6820f0fa4065c4351512032a06fc53f1f962c02062c0df0e3e1bb40838891018a2222096c2810f8e1e0429f855d1625032e067805b086a11243dd812d02e604dc9e080cf00b604b421a84490f7603e4154800f01962bea09bc1ed055a0b6c6f98a3b026e2bc20b9caed162603e415480cb001d04b6067812d00b62b8a08bc68b228a17dc0f68401213e457c156897909f5016e16a805a80ef07b4156914521760f4411c405b819e016c202817300ee30b408b83e92452308c91e8bac822f05cc2028c2d18520a949cc91ad0c2e42ec5d64077819e016c03b82a5022e058430b939882c31b3c2ff86a308121a84340911d118d045e03b80cf00b605cc1528405086a11249cc91c30f761ef430b80a110223d6c85d81d1078e06ec87c89e1076a4e2203bc0cf00b605cc2028435089227943de8f5b278605840ce807b0aa601dc1c6842b0e5202841b4840d06d617542fb91c305ae33e41a18187053a12b408b8bb9186e193485d419d93ca0ed40b04173886a1b2420e86af011a499c22487bd1eb635245d4886d1811059e14b81e9020e117a053c297086a49dc25a87770ef23ce47ad8f2b01ea4f0c02680c1010201f406980a70e261c5a02dc2d500b505466608ab5049a4b6c5f740cb90223ce498580ad033a052c087911e80b7059c067805b01960e1c21a83b702a203e460a415193be072c4fb40cb886a06fc22487bb0f7a3ce47ad93c32232020406580f9185a23fc95080c10449032e50a800f142246b47cb89ce80b7059c067805b051610d422487bd1eb64f0c88c8d490102032c914843508921eec79c87bd037e054407c81730d0a0a94179822482e710d422487bb1e720b3c5dc415182a2072c4f2882f044905464ff88330449016e0b3815100b6288407c8c3e80b7016c07c8c43054a46b409d81ba80b710d422487bd1eb6)) (q (ReplayFast.packedGroup 6 0x26fa0cdc58d1371065e317878e82fb03e402e417b886a3e1422441738942183a02dc05b186d05862188854829710543c7406f80de306a0a4cb6502ae2d3a09fd1ad169d04de6158091188904666168091188d040e9d28b6e81e30a941508b3281cb08a495a8b2a80bb040c132805d01e203941f98137001e0f840db8b61183a305c1198baa81cb03c402e810307e61b2421a8265183e039433c8c1c81cb099407241038232099461082a5020603c209bc25f180904b61f08c21054a11243dd8811182e449c60e411987e603c2081cc1d0276046202ec26518360174132810315c5042693784df06a20c7c1e582f50bb61992081c435076e301202ec34900ba099408481031835042621a84490f7a3d6c007887715922afc44993b9054200bc8e1937d01460422081c0f100ba099400783f116c20fcc081811987c2305a081cc1d00de10d422487bd1eb64f0c03e91190f7e1bf43e086ff16520a8426c91c311f62fe405284df107616842d1856f0a66176c231861b0cc9037e21a8449029e04e2040c13903cd017602e843508921ef47ad826501bd01761328c1b04ca2b8c09b826501e210d422487bd1e821ecc0078c1f07e201bc1f08b6100ba305a037c37917f1017621a84490f7a3d6c88c83f327860fc403e808105160d243df86fd0f821bfc3cb87470ebe0ec409f8103023223ec5fc8c1d14da137c08a912304aa04b419285a10a6614ac97a805d096e01ba09fc43508921eec79c8fcb175504e63dd8f3925421ef47ad828b22324f0c0408138826f099409b4139818204c209bc43508921ef47ad87bb037e003c5b08137050e224c9dc80cd019204c45784137801e2d8421a84490f7a3d6c3dd81bf051644649e1802f01923084098cf390d0a0a940228224825b045489182550b423e1c0bd852b0cd212ec170861b0bdd045e1bc867082173c9c33841078b02042c36381a30932171a078c265086a11243de8f5b01ca4ad460a40e5801e2d8206fc1f31809033e4ff8a25076e266a056c13b1411024695a8f5b0f7a0ff41dc4077801e26ea03ac437182d01660f2813107f500ce06e8138801f016403a807703f6003c10782a100660474218937d089203743e384830f0202545d5405983f601d401980f9001e083c08e848300b101d603b807503f6003c107811d012202b410f843108921f1c3c080950f7a3d047ad87bb05424df406b91c3014a028c0c789fb0032039404080cf18921a0c84b85dd0641033e150937d01ae470c051868501be4a2a056c09100ee01d40fd800f023a083c150843126fa112406e87c70f0202545dc8197176d024603a800f01220a9c0f681fb023a10c422487bb0f7a37cc07c914b1455024603b807503f6003c10782a1023a4df406e80f913ae065c4ec407780660244241809100ee01d40fd800f023a10c422482650f7a452c577407780ea07ec007811d0f1e0a9c0f687bb06821ef203ac1fb001e0474107803300ea01dc150843126fa112406e87c70f0202549148baa80ef07ec007820f054200cc08e937d01ba01dc20e81612452185c9458ae080ef07ec007811d041e0a849be80dd006601dc242922915b6053c570407783f6003c08e843108921eec79c820f05424df406e8075006648a41e38ad515b619dc118407581f201d401981cb0bfe07ec007820f023a451421884490f7a3d6c150937d01ba35244e54075806607ec007820f054204749be80dd2452261a019c1fb001e047421884490f8e1e043de8f5b041e0a849be80d70f76470c05280a300ee01d401983b1015a033a072c9fb019644649e1890f04b5033e15081fb13f6032c07380e9111a096a056c095075d01de07c81fb001e047421884490f7a3d0410782a1006601d41d88077228a175405693c5141502b64cc882304b101de150937d01ba275c415825880eb07ec019807500ce003c10782a10762047421883c7238611249be80a30f761ef43e380dd1e723d6c3c08077012a03949e18081020d01de0198067012101d607c8074806702b40fd800f041e00cc03b811d08621e3c3e38781012a03e41d04033819e087c056828b03f6003c107818f054201dc08e91c30f1e4df405187bd0f8e035c7ad87812786025404080f90066023461086852732037e3128320806707ec06780ad001e04743c787bd1eb6446484f8113228a17540f68077041e0a849be80f9278602043e38781012a1efc37e874d0f76204406b91c3014a028c145818f01be3084157823d0c2e306c0be84ad0356072460e866509be138401940df829e4f2461f40cf815a07ec007820f054201dc08e878f26fa1f1c06e8781012a03e45d540ad83f601dc007811d041e0a8407c843112622b8a053c7ab08620e7c1e68377027e064437686f90f22136c26c846305f2176404fc2d9095902460fd800f023a083c150937d01ba2b5a03bc07703f6003c08e8431041e02440f6809f0f1e1f1c3c08095142e0d3a04fc78f0f7a26444cb918313310246150878f26fa1ef406e8f4113ae273c88089d480ef110c07f807580ea07ec007811d078e1144490925b09a641e48a2407583f6003c08e820f00b30a849bf89cc801f01641f9826500b2003c07c809100ce027c1f08077086a27ec05380750892433c02c8067001e03e44fd87bd1e821a5c2ea81a9180901d607c8067055a07b407887bb0f7a) (ReplayFast.packedGroup 6 0x112c3de8f5b0f760a1c44993b9005e032404093e3187d020e1b982d2801710cc00484490f761ef44088f5b01be4df48e193c900ee002c1148265029e2da2005c8111e721a14143889327720114035802f0192167c378400981f2002c04181bf016a00246018c6f18da060c109400980e206540df843302662ffc6358281028a2f040b38009222e313a0a2c07108663eac0978009189d04ce0998135886646ac5e1922f174d04ce03884331f563f9a05ac00b00e2020c0ca88d30d4a1ad403d80b5180631b45e28297127102d605a8bff05962f0205ac2a5177a22c431081f70e79020e07c800b016a020c6018c6f18da0a5c0c1827a825b2d7c9178b768107110c05a86e1001601c4041855701260e34078812d06863f0a05ac00b18b6002c038855501060e3405a4083964e2fe46258c59027601dc5b9804d916204ec14084330d0a094c9798df114920f7c59c877700fe020c064804d20e2011445c40e7850e4f8a005c0f900e2002c21a84490f761ef44088f5b01ce04cc09a81451746007c661414580e206fc7d587e7188a2fc41408166826b01c421a844902661f1c3c087bd1eb6015409a81390fce312209cc1bf244a14fc109807b17ea220c5d2413580e210d422481330f7620440df91ad1f560a949e4827b119e23b45f182b707c20b22099c7c70f021ef47a087bb026204cc62387eb198504ce40880711f561f9c46c41319ebe04c44748c48826301c47d5813081cf234c352807b244a254a005c0f900e2002c1c680930aae03c47e18343025a110c07386e0825b0e342ab812c81cf002c1c680710aae02d607890b507861ca2005c0b500e2002c07c843501ce31d464c8b8906e6007c22540e7886a039c06f827b1939002e07c80b5045204cc64d807118ea30744998b890016482c54b413380e210d422487c70f02039c6108a851536482c5c640e788921eec4088229054648ec03b8b7916c20dcc9db40b580e2110c073855701260e3407880f91f860d0c05a86e1025b0bc49f240b580e2039c049838d017e155c0788fc3068a02d485a90550e51039e07380f901d231d421a828706e6112c3de87c70f02307414b82bb0e663262074c43508921ef43e38f410f023d7c4748c1e81cf01c42aa80f901ce31d421a84490f8e1e044748c0481cf01c421a828706e6112c3dd87bd0f8e3d6c3c080e901ce01ec041807f037206340968c1d052e0aec0fe876d0d0a326a096c43508961f1c3c0812d11d23082096c287086a112c3de8f5b01ce1f1c3c087bb10223ce4979812d11f6167a096c435025a0392098d2f3119d043e2aa88a50d86098c35085bd0b82101c24d857d0a12043c05792ab0b9209a435d41018aaa0402097c55701263d92000c68d0562023c8f0812f0e3614942ad820b00023d3208ec49f0821045614a82b8820b15041b240f1871a064a05cc6c30171037e14b80f0811f023c1be404f878e013a067c4350585014e0cf805280ef07ec08e407180a605f44c7405d80ba05f403b805307e2262a02ec17d00ee057c3c787bd1e823d6c0d5817d00ee0d2402e8053001e033c06f807115f20a3c69886990d2e01ec29285d50fee124408286cd022a3d7c0d441158db62b42082c431001e041458684f1159d037e3c787bd1e823d6c184800f0886164c1bc839b15f20a3c9f08d310a4a01ec516882d1595033e0d5817d00ba014c9ea80cf00ee0174104817d27aa04141848443073606ac21388b30d8a0f0c3e640cf820a2bec3958af681373dac16340718f1e1ef47a087bb102210d404d8683051e1a6434b848d00e22bea04dcb1127922c52040c91d0261014e03b83f102fa27a40be800f00a606ac504843508921ef47a08f5f1375014e0be805301020514505408182fa282c0d58053086a05f402e8077001e1b549ea842922d61a8c04d85d5010216340cd844912e2068c3df4081938225f4160889c80a710d4145817d001e110c0d580531446211c4e18a27076e0eb426f89fd089605ec3de87c1019a03241de87970dfe01ec03e808102c604e2040c17d0356014c513800f1386288c03b851512fe04cc8be4053851605f403b805d001e10a409a808109d222cc3628053036618140e28e6f1dca080c0bd4081801e017403b817d022a04d421a828b010205ec22480cd0f761ef479c88111eb64f0c03e80cf1082289487c859f13a6461c4d640cf886a05f404084490f7a3d6c9e1807d00f61f0437f8797001e017403b8115026a0a2c0bd80c9019a058c221837909be037c067884b027304e416b8f8b1de904e621183248103288451480b1010104d62148435137e0edc1bc89b9033a082427488b30d8a0f0c02987cc822b01dc214805d02fa003c28a916b039206ec09a84e900a606cc7378f19022a10ba09ac51502fa017409a879f256625b44bd86b1130104d621a8081026a112409c8980810310d45108081145106ee36281bb026a25ec06f8980837728840dd897c839314544b589bf138213941bc819d09d21b140298f18828b01740be807708861b549ea84290d463e642fa814509ee06241d48396838b12443e64135822a139473e4133888612448b881330c2a04d4728800d08ca1fdc1f083050cb20e7432741bb89c63dfa0d5c3f300ed068e37e81a28353003c4c241a384aa4dc203bc07702fa280203bc17d0b0e01da0cec9c501be)))) (q (q (q (ReplayFast.packedGroup 6 0xf845c0405385421e3c13d91c30f7a02847ad80bf2762307a027c391021d002607c80830542001400f804f01220a1c0298081182a094c0048df1096a029405180cd0192322c49586e90cee430a041c091167a02061f88004809f10d403880f90722043c01a804f0542307c7af80559006203479c870101ea1f5c449404f806a2ca200fc0f900aa01c402984430dca007c114804f00ee2d8421a828101022e7c462875501de0ddc5d2835f16fd020621a86fb170d013e3c787c70f021e2c0274073850e058202ac0f9003e0154027807716c1015606f8071000a00c412b80551fb201dc09d8a9a80ab001400f839100aa01ec05f80a126d50156140922525aa2e3200fc0df003e013c00283e7182d013e06f813b184100d614b801f84a600c2004c435052e14a2002c0f9000a09945fc400581f200d421a804f00aa001460e8009022e01c421a8b9d197e007c2244009992e0de422587c70fd61e0438e8bf0800b00d402a8065009e01c40028009086a065422180010d6a020c1ca844923421ef40508f5b017e01ec912889316d501560278071000a002401a8435037e01540a6847500e602041bc867101c62daa040cc3f042632fa039c07306f2112c60e87c70f020a5c3f58917156d01ce61f8cbf0fd61122027c005001200d40274065853a0a5c5da404f80e201360ca84d1014210d422487bb1e7203d414b8c1c806b03e40048005056201c402a8053088600d402686e700ca0234027837909be020404b80ab23c20e5403980b4812f2db4455826d169d020621a84490f8e1e040df8071042614fc5428b5b012e299a027c43508921f1c3c08071009e020404bd1e100e502360328009000a00d4221804d0dce01c423a85150102137c7644081886a11243de81bf01021f9c6204081886a11243e387810502084c095887c80cb03a4026c009000a00d421a84490f8e1e041588071032a110c0a680010d6a0e540268065053a14fc8e1814901421b4c2b0915303aa3ea43594065886a11243de8f5b169e4dac031c7d72449013e5b4853f16ad013603881950d6a06bc221839500c610d422487c70f021f0437f87bd1eb60ac4449807b1eca06d429288e91836137c2ce856d22a619cc46e8fd10c9d00d621a84490f7a3d040388195021a134401a80a126d6307c7af8b60806b155436183d90171001607c80050017099460e4005801600140fd8035009e049402682a104f601661328c1e809b110c0ab82651756019c1fd4005801609945b0800506f2306a002c43508921ef47ad93b9112600bc04887bf0dfa1f0437f87970f76014c59482a111f6306c60a91c326fa0f8403580a5000a305c41d8711010e0644084400b8012110c005804d03f601dc092805902ae0a8408c404d80160024040804d00ca08a45a78b6d053609ea032c43508921ef47a08064810301c42aa86c304c6139c2038429012e01ec21a84490f7a3d6c912889316c1002e0048071001601dc092808d0f1e1ef43e38f5b22421e0460f8281244a045403d83671531002e2218009001610d422487bd1e820134032822916da0a8413d40659ebe307a026c43508921f1c3c0828110fa0a5c129827b1715002e36181b71fda0fea004c0f900e2002c032800908861b940268c0318da0a5c0408475006209345e2408198d231b428a9177150501360328c590012110c372806500e2002c0ca804d0102027c35a8134813f027c458862102424f7a04fcbbb06ee0a9439e862117790206038819500aa0ab423a8fab1e6a216c3bb815502a60ddc07090e501024c8409682a5278e19d41d5408197ee4bcc5b8404d80e22ff414082c5245e0a645df8c67004e0132005c0f900ca316c03280090866002c59b8bff08f23192026c13b12362ff45ba809b009a319c1af8c4c80cb03e40328009013e002422186e500ca01c40408053020a0de426f844d0f761ef43df87c71e723d6c37e878101ce04c429f82d11f9625344888c370baa031c1368c48818f065435a81af18261a8c214892f185a031c16c82fc82632ee414b9225150a4f1c03d8a6906ce2d72073c009010201c4032810506f211343e387810f7a3d047ad87bb09be110c372805508ea039c28a81311b8e04e47a78b6e820b310c9b58435052e02840fc825702a1019607c843300e202040df800900ca325c1bc844b0f761ef43e38f391eb61e047d580b1253a0afc40880711f56236a058d2a1176a239c1664065886601c4040800901620de426f8065088a1eec3de87c71e821e040828131054a3eac08cc27b17a50416032800908861b9403881950d6a039c5d58677178d039e0ca86b508ea04ca058c43300e211243dd8811235a06fc7d593c911c62ecc5f082b707c22f62040c0f90101027e62381171981020604f8081001209945998c4318922444173409f8102002404f80e7165e02c461f40e788660a0407381050451039e0738379192d041637d8c96813f10cc04f82290546053c13d89311881027e21984490f8e1e043de8f4125e63d7c620881b1661020600484430dca01c41af8081020a027c3388c46813f002403884430dca0d7c0408105089a1ef43e087c71eb61bfc3c0878b1886304c93785251f321a8421485d5125e30b408c809f006904ce1ca80b58a2a3c62040c0710012110c372835f0016020c0408229123a099461f40818866) (ReplayFast.packedGroup 6 0x48f44d7804d133d0046008805707e600ca026d2d701fd005e0088059002e013402d805309aa01c202dc5fd00e1014e01880530451005e038801100b2109426a85fd2766005c150803113ca27140398a2880a726cc4d793cd134100ce0388425002f0a8405640118022005c11489a91ee226c200bca010022005c02c8071054a10d421280530f1e00cc3dd87bd23864df4945912f01ae18a431281c300b6052c23b405b93ae4b5c49889e2802f10d40188905145601dc782878f1f961ef48a589d880230164221801127aa03fa008c059002208a42c389a8802301c421280170062110c02d80530d9e004407f4053854204ec91e843513aa014c9cc89c10c2e248449889e080b70a840388555084a00c450a878f0b0e1f1c9be89c50f02037491389d9145240044c08a8513ca1b543cf4059934e015c0a78a0680af00c4506405394be2432018c00500623f2200bc01700e1013e48389de806b1b9c7f64031800a01c401880371376499c221804f0d8a00d41d1404f80e200c49918425086211243de804f0fce289a027c42502da282a026c42500e100c692d8030806b1b141af805c806301c40188035000a005c5018229029605b400289af07e626a201ac03124ce00d4002883705cd00d60028a06806300145054027899208fa008d3010021007e0e68a28802b04442de85c1002715e43dc40098c6e4912002c0f9000a0fe40388009032a004c35a812f04ca01bc21a844b01021ef2009c43504ca004c0ba844b0f7a01c40048005002a0594040401584ca308421a8265002605d422587bb102201c400480051f562eac1f48074802700141fc800900e2099421a81f708961ef43f38265000a00240388447183d002600283f90012004c1328435000a01c40788015183e007c14786830f761ef47ad80e5054201141738c1a802b10d43138c21002a007e037844a802b1eec3de88111eb645e402b80e4802700141fc8265086a07dc22587bb1e7200246028bf9182a0b6436b8b6100ee3f2c25688c31755000e230922500061bc2004c3f3000b03e4009801f00e20024002802701260e241f880bf014200d400a8030806b00d40278b6a806b10d414b80f523f23262013c027003e042c029402781f2007c0388009009a009a018c0652385009e0048071025e00141c88013003e10d40388009004e0194029803117123f6402c80f5014202fc03d803517a1016639887e71931014e00f8c1c806300c41228bd0804f004c00f843500e200240028475002a0fc454b802716fa2e8c36c8ba0804f009c027cc451ee230a2013c29704a200c2009c0f900e200240ca86b5003e10d400280270026013c0008f2708961eec3de87c71e723d6c3c083f100a62d647e583e71725014e95a8bdb0e3a30a2027c013004e01c400481950d6a007c21a8009037e3c9c225804f183a1eec79c8fcb003e001414083e70aba32ca027c7bd1eb61eec79c80b117e5004e01380710012065435a801f029a0ab40098f270142216c9b78c46804f01c4004801f086a0014221839111a612fc352804f00a601ec03280271fb20f9c5e8803502ae30ca01ac0310596092c55c402780f6110c01387c30ada44bc0458ba301a2329a013c509258d007e07c8027006a007c21a800500b20a3c32f8fa480b300141f380c4806b007c01380710012005421a800507e217ac22487bd1e82425c09b8b6c803f0164013843500e2002414082970062093412b805b00ce007c055817914b2298c48a8a66803f001414b8031049a00d400f406780b600140388009052e00c4126803500b2009c086801f803e0f9c5a9405b80e2002414b84350bda217a02cc02700b2019c02d8c2100ce0164013805b17560a7403886210d0e1cf40508371043605d202dc07100120a5c01a8031049a095c02d817914c6299c1e78a6880cf016401380710012019c4a9881501031f9c60f406780e2001414b80350062093412b805b1fb2299c9178a6880b72d6c9178b5c80b3009c0388009032a00141568475002a01641f88c811215016614b80350062095c529922f14a1009e0388009000a009c000814d00b2016c1f3814880b710d40048071004e001402781950d6a01640ba844b0f821bfc3de875f1eb61eec3b3814d05620a1c048889300f6443c0da8f650aca044c29281e11836016c14e824922da4684050915303aa15b409e92810b39016e1f88bac80b301c40048027029a000414b803500cd009e0388009032a1ad402d8027086a001402c817508961eec4088bab02ae43e41f38c3680b3002414b8031049a009c04081bf11aa0adc5e6402780b201c40048027002602849b5810280b701640388009000a1a940418fd901122eac1f391ad00b5022614b8031049a095c52d4083810604fc5b74083852e019e018824d16a1016604880350102305200ac19501c60054291886480a706541c884bf011204040938509030e1f0a005d3570b06129a004c0f9001603e4004401f82ae09ec5ad4009803e0024114805300b201dc150843501050166150827b00b210d415091c301061e3c3e086ff0f7a3d6c9be80d7014602943dd815700e2099447d8c1b17560abc03390c9182a185c10b80a703321ad4602408392622d82029c009045201c400f80050722043c029807716c201c40028391003e043c004828100ee10d45c58b830cbe)) (q (ReplayFast.packedGroup 6 0x3cfa079c5450af216f2048c9e901f60242065c28305320aec3bb843b07be1de47ad874911a2032a06dc3d5042901ae21c829705061a0c79f82bd0eee1de479c80451eb603cc69880db00d611820e7c5bb0191043607c8080815703e402b409b8512026a01bc33f03b9000607d8001015604340648037009a055c0e78052813f19140fa83e1013d07fe141828d021107f606e813283f307dc02941d5832a02ec05e83db215a07520fbc01b00ad07ce7ed801480fb01f437441f18306019a0f7c3f3026107ae2f0866683d3045409340ad820a14dc05641e79d86165c7624115822a14dc5c341e581ca03ac86780d6811313cc27e808883c71a1434180a4838304640a68141038204b2098c11902823dc409841e18b26065e371819725f507762b9917b20623cdc2e68814839f0a0c0e74165862605920e9c2af11ed07260e4864f06da0d320e8c3d706523d1a0e7c70d0e81072632781c906320c2c70d41c99c260c4c77840b3832e02cc78f41c5852e0a84058415580d621a2088c43903b900ce01993aa82033b3c7608ec881c3128c49140558216006c0884033a2961de2018c635089d001602b801b0062038400284750066072437081c508160152070c057006207b48af8101021a038422e80a2820300c402b80a9020a006c0af934f24ee401453a81550ef21754292838d1eb634c410e807b252900c612b8057055a00c4451803300ca04040f6810d087203ac0108f3901ea028426890c904ea10042a7403184ae0ab40e780a903da038c6f98031004203aa0e7c005038a11d40a38887004207220e6c09306cd072e37b81ea839304141298126838b028c12981128387006c37341bba19e02140988149052637c20dbc6890e4247020d9c14d049e04b202dc6e702f6016a05ac0b50a6a02e20d6c10101a203a40ff80e68357053c12580d6835303ac12b810483470bfc3ed8976834317cc0f88218833b04d47e5814c8337024c2ab838d06d1064618c8190800b00141064197800a4bda00dc0050035064e00287a680a300140284191800a0e0a0c6c005255d061e002934082fb001463e417b800a4baa0bac00523a905b6002888082cf00145624165800a0dea0b0c00512a1057e0028cb882af00146384155800a31fa0a9c005070105460028c9e829f00145e4414d800a2ec20a5c00517d105260028bea828b00145eb4141800a309209fc005168904f60028ca08277001457f4139800a323209bc00518f504d60028c2e826700146574131800a30ea097c005181504b60028c388257001445d4127800a2b32092c00516f504860028b8e823300145b34117800a2e5a08ac0051731044e0028b9a822300144c9410f800a2b62085c005161104260028ae8820b00145834103800a219a080c005154903c60028a4c81df001452040eb800a28d2074c00514c1039e0028a6e81cb001455640e3800a2aba06fc0051539035e0028a8681a3001455540cd800a0dfa064c005191d031e002892c818b00145e740b9800a2cea05ac005169102c60028b2c815b001465a40a7800a320a052c0051979028e0028cba812f00145854091800a3152046c0912626025c046409f8ad6174a04bc0912626025c0c381f50ff5025e2a893348123106c44280b7083502360ca93311ec9022e00280fb187502263478691015d021e24f88008107001454a408180ca0132036c2830d060afc6f887a91ac61ddc3bc85df0bd2149c29a8751008a3d6c92a80c9019a08043b6806d010e1c4437486eb0f9202942b8814080ef001457a4065800a03ec00d8c9301f601bc03283f3000a03ec646800522c23222039c00501f6006c0398077173232f4651827d25aa4ad203bc0fb00e601bc002933c80eb0014075407387e60192038c005167d01560028299003632e45cb90cf1e8631fc8bc838d0ada0152032c00500ca03ec648406580ca01c407d805280e3060c07d806f800a2e12033c005192101562de852500aa347a032c00501f6006a030c40b204101761ae90e280b700142b5806080b300141068c3916ce09545374057800a2812029c0051925013e00285d0809b001460c40338b020ac40a387ad2702075c324887304ed007e0028bb1046630e200bc005191100460d6801e801f3254002c017000a003c00880371f9100c613c845c802f00c40088071032a0134018843314e6005c5b0403180622e3400bc005002e013c029801100e200cc0ca878f0f76015c9a880330f1e1eec4088057086e1ef402c816d0e661f3c1f98bb480b300cc3c787bb1022015c21b87c70f022edc97983f317e1015e019878f0f763ce4038803100ae3f2c5fa4057802210943f1878e80a70044156804f00e200cc0ca878f0f7a1f9c64080311455013e02b805300ae013c019843308921eec3e388110f0210dc02c89c6809f004402b801700e200cc0ca878f0f7a3d6c449807b009e004403880330f1e1ef47ad889300f6234c3dd80310886016c1f986e480b701c40088195055a10a43518f990bea22dc0aa92e8809f3d9494d910f12b2152438c80af02aa23ac0d0823e802f005c21984490f8e1e04027805984fa49c2027c017086611243de8f5b009e014e0088071032a0136219844926a21eea00bc017006701c40028424802f00c40cb8a14802300140388425002e01640188443002208a44d889b302da) (ReplayFast.packedGroup 6 0x13fc1ca833d003603a47d4849b024608740f441238052048c1028df7046a3a62091ceb7046a380208ac02b21aa4342069c0d31c5d03a627f84650a02140c48c40d39e0608d478940cb9bfa08d475940c79ac60d446f840af89fe02bc23280cb093a13fc05780c90a06031a065cfb30191031e22b809a815f0dc424f849d093202bc06380d306d20cf403d80cb04aa4802069c503041a055c065c0fb018f140c10689f5015e0dc424e849906d2096c4ee828300f6474469840af83f203ec24c849b1416115c8374069815e3834772823904623b840348ee681873bec71380911e3102e606180b9048608f470540c39db638240488ee28173381c1188edc815f383476f82431dc9027e72f82431cb9026e04d82330472385a04dce1f04863bca04ace2d1e2208d4780406b81520782028c51500a23b22010c2351c19003e019805300ee00d4007806b05320084205881122b2185c0f690bb00e247c404a406b80ae031c0378065013601761f48066806700d4029800f006600d414b805300ba01bc0298f7107e6005a02ec067001e2344065806f04ae0bdc0414035843e03a4026803500ae006c035809300e20174435805281270a5c0338093005e01da049c0b9269e059a035c0e9009a015c00d822900ca02a4000806b0126013402b801b045201940008035057e1de403b8f5b1a92055a049c29700090176029805d00dd00d607f804d01d2006c01a822900ca0004054806b071a01dc00c805280d7032437380e7029e3a9a01ac01b009a03a40618093019200d4029806b00c9024e049838d0a86155c0cd8651228612ac0e983010afa02bc239809f00c9030e074806700ee013414b801b01d2087c038802f831e02543bc805300ba0a3c3418f5b1e821d5c92a8d31212e440401780c301a6175c0e540e981fe0fa4241808080d70a049c7822d0ef201ac890813a819b0a5c140888b026500d61f48034807f00fc049845a8183159c0be8ece814b050c1b340999d623ae403fc2351c0901f671382351e1500fe0cd86510d8e00241c6812303e600fa00cc27f033e0a5c9c78a750ef214947ad801900f6069c1b48aa1005101760f8804c80970e3c0558391071e03fa01ec0a30226178c052401f803e0462016c1f70ec900a601e8e710052017419683331bde39b473584b300961224016807d07ea0fe43a1870704821e1c3ec8249049e0d242c9807f0156023a03fc489096609043ec83c5049d01763ff805c80fb37bc01e8c531ce10176014803d07ce0fe41f88def1cde39c4734818b02ee034433086631cf639e473b905f0f0642840e74029807a39c40148e6f046237ba014c455007a39c40148e6d047637ba014cd2700ba39ac014835706b220fc1e987db007a06143f08e671ce2390c7278e692072088c73b80e920aa074411f405d807a39c40488dee805337bc727803d1ce208ec0488231008e39b47358e6f06de390c73b80290182121c03e87b100ba1e1417582e907ca0fa41eb8e371ce600342328e7921260c9c258865d0b8639d471f81610a32055203ec03d1ce20fb41f983e10fb61f840c280d10cba098201ecdef02a639bc01e8e6d067208d473590dd00fe0d6c0de8e731c86393c06080cd005238dc025807d013219f40fb805726e60e348e240999cd2390c73b821d040e049c02b801b071a045203ece6907620f0c73b821d040e04ac069812700fa1c5a03fc03d1cda054c7378339046a39ac7218e4f018239a4066802921ba38dc0258fd306de0ec41e083bf272a39dc103812b024a034c03f8098819b03340a9c7ff02a639ec33f819183ee015c07c86e682a700f47368239066e39ac2c98239009606440a98e730f3a16947fb8e750972091201ec331007a37bc0ca825f1cde090c12e8e6b093a01a41f183eb0a0a098e00682ee84c333f473c4195866209740ca851484bb0cc412e40cd88aa39ba01ec2611c7e097c73781951c9e0cc46f7803d04860d24735906500d2390c2c98163019909862638331060500f60508e6f1bde090c7358057065600f405f425f832a097c2db8e7a84bf0cc428a825d9f5206020cac67f1cf5023e00d86e71cf500960f6910f032a023c7b282ad004a06d212dc0fd00ad092e087824b01d5096607c804c84a707fc129869904ab14dc03b4253901e1e040d9cfeb00990446084813b00aa04141408110835304240878469027505d60848f3f027505461e181c8829f095c0d4822d02bd039e07580e5045a039a09fc1750366039a06fc13f028a037c1298150826f020c026824b018904be0e280d7025e053c05c813704a710e406e91e505c506ce0ba81b284a342b47d0424f861213aa0a9c30902a509261848ff8848b0c2417c409186360242121c319012108f618b809084770c5404842398626024211bc311012108d6187809084670c2c0484231863a0242115c4df01210056363801484431b1c110422987d21e32107c337041d038687180e0832300b40c840878992021a004c6c70011089604589e284430ac440b421b8232053434d8140842f07dc370421387120e1402b420f87da3f4a0f3cebd03ce3af42cc859b1d9508361ba80908413447c3c940cd819a436434442038022280a0aec091061a3ee40ae41c98676072404842019d2e07d616c809083bb0efc4a24111857a1ddc341804503061de47ad8f390222))) (q (q (ReplayFast.packedGroup 6 0x52a034c29707e21ea46b185d50a4a0f840ee8307085a3a6c6fb81a304723a62031c057000e00fe00982b5007d014615a81f70d52003e0078002808b07e402b80451eb61de414b8fbf03f101163ea8d308007015c001800703f20134141938f0eee1de479c8f5b00c60182001c1f7019207840fc804d030e03140df840b01920a0c0fb81e3045a05a49c780d901aa1ddc3bc8f39008a3d6c0018060805b07dc0cb401f80ee14f40ab401b803e04d200ac3e700130144016801b07d20f8400480f9001200541cd4051805a116400d402d805a03ec1f4801b005a001c02880278a2a02540134051803600b400380c907d20144115806680a3006c016800707d23fb405991b900a100b61f2805680370f941f083e900e601ec07f801b005a0f1c10f914500d2064c0b18e4d1cca06dc717406980b201a203dc79f00e70f941f083e900e6002607f801b03860024370407387ca02aa013c04b004e1432025c515012a3dda016c3e5005a0fa402b801b07c215ac93680f90dc100b61f28fed07d20f8402b801b01f215ac01680c900d60142016c3e107d20f9402b801b0ad607b4003802d047e3ea406d803b813601f2016c02d083212842e04021852e071a00ec0170a2a02541588f7701d21ada00bc853012a145200ac0fd00ae001e1c9801b071a014c0ab90cf000e0e4c03b400d827e006c03b81bb02ad001e05e80bb0042005c003858104a1001e1c98017002a012c1c680bd004206f47dc803b003a3ea4003800d07e600d40ab813f03f2071406580c70099003602590f3237a132424f800d0a2602249624021817600ec025801d1f52001c1c9838d0b5216d42a88545002e00548a9826b246609a40d783f3004100760ea839300e20e4c055801d009900961f08014803b00741c980ab0036003c1c991410189007600383930105005e1c9800700360e341b880bd00e6005c012808300f60074929407b8156020c2c4804b1f5201ec0f6807f010a0232044c1ed221e16cc2648089215a21bc3004085810a4512046d1cd02b9021633e815c80ff19ec370407b8b1202ac025815902b60acc879800d05da01ec2dc81b90996085a03dc273221e012c2da81b100423cbc4b281b4804b02f400b858900e60e4c05d80ab000e00941288fa1041607e42928291051e08642ea8695101e1e0403d4021827e008203dc04d026e0aea039c0bd0726001c2d485af0b5a005c2c48f650372412c0cc808303be05aa00bc393015601cc0264007871a012c1c980070b5216bc2d680bd243e02ac03d8085031201fc00b408587c20e4c00380bd0b52487c08640178036133c7d480e1002e412c2c88467033218342458084802f006c0468179024207e2003c0170726001c069c3f30029001e00b803b0726001c03fc01b07e601cc09840178076005c1c9801b009601fc3708099071a20640258fb90f8a047c0c540858326034a010cee100423b7a03fc393007602f41b3807b802a00fe1f08080802f0e4c0258fa9002e062419781d911ea01c201dc3930155005e0258fa923d9005602b8009824607e4349800900260e3402580150d8e00ec01f93a324ce00d400b804d00f602f403f8df91c7608ec7568507049602140d5407f809601fa03dc6c71d71005e009838d009600fc9d1801680770bfc82c93cf0075005e00b820102ad005609180f3002700fc00a807b0d8e06842de85c10afa004a03dc01500f616042dd82b1042207e4091803f24ce037c067800903fe1a3407b80f51e8221fc34b826f04e2175489881d703b608741048129217d03d614b858124ce1cc43bc80f5057e028409f84d103b209bc0bf821480f7048c0fc926701be00240ff8107009a01ec7ad872d0ef2203c033849508d6051203dc1f90246037c00a8d3100f602fc1fd850924e6429c0564107838a04fc0854015802a037e9338034802b00fc07c8125034204ac083801507f2128c06f40158d8e00542be816e81bf00240fc81ff0246013414b812f01be07d409b8e96824b04f409181f90a4a049209ec123027e0fec09181f9019e149428492731f3a07241b180bf014203dc68f872f204104ae36385070b7e147441288cc820f088428f8106824b03dc14b8d6281ef050409a812d01ee053201fc0f9024600d4032814d028204d49b18118801304ac0558123001200fc00081c503f2042c09f8fd907f5042e092810a81e7012c1fd403f80ca0702004c6c70156048c04090e70012068407988cd1291002605e8123025602ac4578081007e0fe41b881f9051e001c09781c50342002413390ad043214942ea86951012202c3d2879b009a037c0fa83528013162488780091026091c923412b815600d2093c2b50069048e09181f8824b005c3a480668247005c933804d006a0a5c02e87370189048609081c10246060c09e4123830623c40a5412182f6046408b8121052e1d22085c141025a053409a862303d503a626190750a19032e7038ed904763b72057ce991bee08ec74e40ad8b76079c0644095815e1274281809501d23ea40658eaa80fb01f477d4095893a126427f85030a0203a47d48455015a064404a40ad88aa015c24c849f0a0613fc1ca833d093a126c0918eaf0036127c24e80ad021600a40d380bd1c7502b628084ff015a032424f849b0a6e178c10e8126815b02b40af412388aa015c24c849f0a06) (ReplayFast.packedGroup 6 0x240058e25047a38a2005c09104863c5a004cefd1c2a08c477c4007846e08ec712400588ae0002001c4550003015c07c8001000a03240fb8003000e057c096822d0209001e00280570386001c06481f701823b24270822b01ce0fc4109804f1d4e04046d98663111e183476b4003800600040fb819f001205ec00582970026003c0294013800a03240fb815f00da045a007c8d100dd002e004817b03ee08940a6812d0232086c7af88030ece2f94007400980ae00140e18007001204b46c78007000a03248bb80828013015c00281c300ce47d40624003800607dc019804c800700d4002800100ae070c0048007000a03240fb800a8003001c00280c903ee000c0558013006a0fa40008009001746e40f04009800e001406481f701ce3a9c76481771c09000602b8081000a0004016400387d2015c07c800900ae000c00380811b1e00bc00b4009815607dc00f80568007001c05580831d0e1d141fc8007026e02ba000c057083e00040014007800a002400384c90016003628a80950a19002e02b80f9000e002c0b180050012015c0e180870992023c702802b238e1c1c3c38fb5001a0bec758400d800a07dc24b824900720d240cf80c08017001400480570386001c04384c9211a3b3c0478e05001a05c475340098016015c07c80350012001401640098016015c07c8013000e1324002814707f200243ed8511093a0262005c05701f2001c00a817f0052000c00d82b10032058c0058005019207dc00e8e051d4e3964023802b00be045401b87071dae3ed40108ecf109a223c35c866f1051008629785371fe10076002801d00ad006e00c8007002a05fc0b1800b0992135c00280571f363e9c0218029010207ec00d801d8cfe070a00dc005019207dc0608e051d7239641a4802b00be00dc38387091f6a1e8408d816505b900660038015012a132400283e907ce143200ac00b000e0014879801507d20f9c28a4015803200540108108802b00140648015045a092a00ac297000a03243e881a88017015c001800503ee0054000800b00360fa41f0805a8037063402b8065029a04d406e8e528017015c00a80030002001c04a817f0016019400c814d026a08bc450400b800a015c1f481c30015005600390f300ae00140fb801b07d20f8402d801500e9006e02b8081002e00560028057224202940e68779036602d2009c00503ee00d437140078036001c05580050192015c0fb9077006a1b8c92980130a16060400a81a303c20ab405480310922047405d803a802700d40fc8005019207dc07380e3262e004a00dc0070156001401a801b002a00b484c92a6802b015c17b80150101006e0558057000e005404080ab000e001402b81c3003600d406481f700d5006e00280c903ee494c0734007800a02ac02b80230386000c00d843f000e00f400e83dd000a015c0e181f7009d001e00280ab000e03240fc8253016208b40b3401b804602ac00d803d004a008400bc037002d00f600280570156008c0e1914724a6020a011c0ab000e071402b83e90102008c01b828f005e44843bc82bd009900de0fb81fd029100be0fb89fb00460fa400280c9004205d40b3810902da03b4191402380ae0fa404081c5000a032400b80210046059c084816d027610e41914023a242033c927401783ee015c066808a800f02ac00180570046001c000801700320084012c1a9020a0424126810e802f015c00080050156070c15880c903ee10fc005801710a2127c92f80e6800f001405580570046070c001801b0016025424f925f000d006e02b80650035008e05581f700ae0fa400fc0190042007c03281ee8043001406487b310063ce40ce8005045a032200fc0ab0006015c00080768033000c0fb805701160524099806508720374000802100a9004e00280c9020603bc01b80e280170ac4005400d83ee039400280c900ae14d429b80d7067a03aa003c0d1000a015c0e181f701ca03c402c92bd215d001600980190156001400181ed03f2015c003800d10fe011439880a100c1001606980048033043402b401387d20012007c3e102690016002800d84b2015a002c057000e0ad402881f9000a003401a80a30306011408980a122b60182006c1f9000a003490182b500ae001c01f8002801b015c15a813f000e000c00980c508d20f8409c4005800a058c02b82b5003e00d400c800c800b0064007805103f20ad40fb80570046000c3708297012e029c07180050a7a02a4774803d034a05cc775402380ae003c2c08007002600640fb802503ca0194017804907e2008a024c3c3206500be02b802f02524e4c90780b709a100be02b8007002616041588211013a02fc1d3871a80471fd482280ac8033003c02b8007003e004c00c83e100ae00bc15a80350046019200cc2b500ae001c0fc800f03ee058c00c8076804706b402b800700260fc417284cd004617e40a885b1201e31ca011c057000e004c03c9033223e44c41d38022805f0ad401a85810562015c003894b066a16fc03281ad098a19542e4821d223e012200fc00f056a07dc00186e1052e0014753400f856a07dc007807103f2018c0178297003e358a017c06300ae001c009812707620a5c15a81f7005e0174126809280c7015c003801300c607e409383b1052e01a41f0802f856a0444017824d00cd00be15a81f7005e)) (q (ReplayFast.packedGroup 4 0x1e00180090036001a007c01700260064008801b002e00640098005002a000c007801101861f6c11f800b0036008c05c801d13aa198401a8efe803b089c00d80b88023003c00b80151406000c00280130061003e00a8005002600040058017004e080c0258025003d0036263800c80030054000800b1411000600b8019002600540018005001e00040149111003a0042014c02903910006000802e8023004c01580170fb6280c32d823f00220022014cfd30051003e00280150026005c007889b005a4f3c88887de805b0014001802d00263ae478d82391c5d00b600980190006001401d83d5043a26f2010c013002e00b49e791110011003e010800f0cb6005c00c937300260bfc2b5800500760f54410858f0082036a01bcf151e3a08e47184035848608f47154007800e3c5c71482391e1900ce00280288047008c04f80910462396a017d3cf007500a60198029005e08e471540339e323c2c11d8e268063104c00383ff005f08dc014402d802e006400dc01b1f621194131402b803220c2003c0071c3a08c478440299e1e08c470f402589860032011cdeb1bce08f46f64001841e0002010c6330001007e21e8000803b1b2c000401b9f66000200cc3ed0001005e1f28000802b03ec000401387ea0002007c38b0001002e1fb80008013) (ReplayFast.packedGroup 1 0x180050c2e008400980030002002c002804b006500160018005002600040058019002e003c003800d006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28575 : (runProg 6 (evenMask 217) (s28575,get4 s28575 0) p28575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h15 h24 h39 h46 h64 h76 h79 h80 h88 h94 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1317,(R (R (R Z4876 u8 8) u39 39) u103 103),Z1317,Z1317⟩,⟨(R u45 Z2306 45),Z5715,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u14 Z264 14),Z4349,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5380,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2521 113),Z5809,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3100 u92 92),Z7564,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z830,Z4527,Z830,Z830⟩,⟨(R Z1813 u103 103),Z5496,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2669,(R (R Z6192 u74 74) u92 92),Z2669,Z2669⟩,⟨Z3337,(R Z7762 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4798 u8 8),(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5625 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2822,(R Z6528 u92 92),Z2822,Z2822⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1363,(R Z4898 u8 8),Z1363,Z1363⟩,⟨(R u109 Z2326 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,(R Z6857 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z300,Z4402,Z300,Z300⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5401,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2553 113),Z5844,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3206 u94 94),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z908,(R (R Z4592 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1842 u44 44),Z5527,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2719 113),(R Z6288 u75 75),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3427,(R Z7841 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z1101,(R Z4815 u8 8),Z1101,Z1101⟩,⟨(R u45 Z2089 45),Z5650,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6570,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4033 u8 8),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5335,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R (R Z2433 u79 79) u103 103),Z5748,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3037,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u1 Z408 1),Z4458,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5423 u39 39) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2591 49),Z5870,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3291,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3291,Z3291⟩⟩,⟨⟨Z955,Z4663,Z955,Z955⟩,⟨(R Z1894 u39 39),(R (R Z5563 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2762,Z6436,Z2762,Z2762⟩,Z3503⟩,⟨⟨Z1160,(R Z4835 u8 8),Z1160,Z1160⟩,⟨(R u108 Z2173 108),Z5669,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2892 u88 88),Z6660,(R Z2892 u88 88),(R Z2892 u88 88)⟩,Z3761⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4282 u39 39) u103 103),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1474 29),Z5358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2502 49),Z5781,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3061,(R (R Z7376 u64 64) u75 75),Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1737,Z5453,Z1737,Z1737⟩,⟨Z2646,(R Z6024 u68 68),Z2646,Z2646⟩,⟨Z3313,(R (R Z7704 u64 64) u92 92),Z3313,Z3313⟩⟩,⟨⟨Z988,Z4722,Z988,Z988⟩,⟨Z1967,(R (R Z5600 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2781,(R (R Z6476 u24 24) u88 88),Z2781,Z2781⟩,Z3566⟩,⟨⟨Z1254,(R Z4856 u8 8),Z1254,Z1254⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5694,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2958,(R (R Z6766 u68 68) u75 75),Z2958,Z2958⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1327,(R (R (R Z4880 u8 8) u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2314 109),Z5719,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R (R Z6831 u68 68) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z276,Z4357,Z276,Z276⟩,⟨(R u29 Z1507 29),Z5386,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2525 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7575 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4541,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨Z2673,(R Z6224 u74 74),Z2673,Z2673⟩,⟨Z3353,Z7774,Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4802 u8 8),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2069,(R (R Z5629 u39 39) u103 103),Z2069,Z2069⟩,⟨Z2835,Z6536,Z2835,Z2835⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1374,(R Z4902 u8 8),Z1374,Z1374⟩,⟨(R u109 Z2361 109),Z5735,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3016,(R Z6872 u68 68),Z3016,Z3016⟩⟩,⟨⟨Z329,Z4422,Z329,Z329⟩,⟨(R u93 Z1581 93),Z5408,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z5852,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3211,(R (R Z7643 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z923,Z4618,Z923,Z923⟩,⟨(R u108 Z1846 108),(R (R Z5534 u39 39) u103 103),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2737,(R (R Z6356 u24 24) u88 88),Z2737,Z2737⟩,Z3455⟩,⟨⟨(R Z1116 u24 24),(R Z4819 u8 8),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z2121 109),Z5654,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2869,Z6592,Z2869,Z2869⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4042 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1417,Z5343,Z1417,Z1417⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5752,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3043,(R Z7249 u74 74),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z465 14),Z4467,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z5968 u68 68) u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3297,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3297,Z3297⟩⟩,⟨⟨Z968,Z4682,Z968,Z968⟩,⟨Z1924,Z5577,Z1924,Z1924⟩,⟨Z2769,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2769,Z2769⟩,Z3517⟩,⟨⟨(R Z1170 u24 24),(R Z4839 u8 8),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2205,Z5675,Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4298,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1490 93),Z5362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),Z5785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7501 u24 24) u88 88) u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4502,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1759,Z5459,Z1759,Z1759⟩,⟨Z2650,Z6046,Z2650,Z2650⟩,⟨Z3317,(R (R Z7726 u64 64) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z993,(R Z4784 u8 8),Z993,Z993⟩,⟨Z1973,Z5604,Z1973,Z1973⟩,⟨Z2785,(R (R Z6484 u24 24) u88 88),Z2785,Z2785⟩,Z3575⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z4860 u8 8) u39 39) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5699,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2964,(R (R Z6770 u68 68) u75 75),Z2964,Z2964⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1333,(R Z4886 u8 8),Z1333,Z1333⟩,⟨(R u109 Z2318 109),Z5723,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2995,(R Z6840 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z286,Z4365,Z286,Z286⟩,⟨Z1553,(R (R Z5390 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2529 49),(R (R Z5829 u39 39) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7589,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4549,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1824,Z5506,Z1824,Z1824⟩,⟨Z2677,(R (R (R Z6248 u24 24) u75 75) u88 88),Z2677,Z2677⟩,⟨Z3372,(R Z7790 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4806 u8 8),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2075,Z5638,Z2075,Z2075⟩,⟨(R Z2839 u103 103),Z6548,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1382,Z5316,Z1382,Z1382⟩,⟨(R u45 Z2383 45),Z5739,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3023,(R (R Z6883 u64 64) u68 68),Z3023,Z3023⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4431,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1594 93),Z5412,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),Z5856,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3237,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z928,(R (R Z4632 u39 39) u103 103),Z928,Z928⟩,⟨(R u108 Z1852 108),Z5540,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2746,(R (R Z6402 u24 24) u88 88),Z2746,Z2746⟩,Z3462⟩,⟨⟨Z1128,(R Z4824 u8 8),Z1128,Z1128⟩,⟨Z2136,Z5658,Z2136,Z2136⟩,⟨Z2877,(R Z6600 u64 64),Z2877,Z2877⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4254,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1424,Z5350,Z1424,Z1424⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5760,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3047,(R Z7323 u75 75),Z3047,Z3047⟩⟩,⟨⟨(R u14 Z478 14),Z4476,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R (R Z5987 u68 68) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3303,(R (R Z7682 u24 24) u88 88),Z3303,Z3303⟩⟩,⟨⟨Z972,Z4697,Z972,Z972⟩,⟨Z1943,(R (R Z5590 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2773,(R (R Z6456 u24 24) u88 88),Z2773,Z2773⟩,Z3536⟩,⟨⟨Z1192,(R Z4844 u8 8),Z1192,Z1192⟩,⟨(R Z2212 u44 44),(R (R Z5684 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4314,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1494 93),Z5372,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u108 Z3081 108),(R (R Z7506 u24 24) u88 88),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4510,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1763,Z5463,Z1763,Z1763⟩,⟨Z2654,Z6080,Z2654,Z2654⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩,⟨⟨Z1003,(R Z4790 u8 8),Z1003,Z1003⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨Z2794,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2794,Z2794⟩,Z3595⟩,⟨⟨(R u93 Z1287 93),(R Z4866 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5705,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2973,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2973,Z2973⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1356 u74 74) u92 92) u94 94),(R Z4890 u8 8),(R (R (R Z1356 u74 74) u92 92) u94 94),(R (R (R Z1356 u74 74) u92 92) u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3000,(R Z6848 u68 68),Z3000,Z3000⟩⟩,⟨⟨(R Z295 u78 78),Z4374,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1557 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),(R (R Z5835 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R (R Z7634 u24 24) u88 88) u92 92),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z898,Z4568,Z898,Z898⟩,⟨Z1831,Z5516,Z1831,Z1831⟩,⟨(R u49 Z2682 49),(R Z6276 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3413,(R Z7807 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4811 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2080 u103 103),Z5645,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2846,Z6564,Z2846,Z2846⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4018 u8 8) u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5325,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5744,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3031,(R Z6958 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z383,Z4447,Z383,Z383⟩,⟨(R (R Z1628 u24 24) u64 64),Z5416,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2587 49),Z5866,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3259,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z933,(R (R Z4643 u39 39) u103 103),Z933,Z933⟩,⟨(R u108 Z1861 108),(R (R Z5551 u39 39) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2750,Z6416,Z2750,Z2750⟩,Z3488⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R Z4829 u8 8),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5662,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z2888 u88 88),Z6620,(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4274,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1437 u12 12),Z5354,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u80 Z2481 80),(R (R Z5765 u39 39) u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3051,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u15 Z529 15),Z4487,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨Z2633,(R Z6000 u68 68),Z2633,Z2633⟩,⟨Z3308,(R Z7688 u92 92),Z3308,Z3308⟩⟩,⟨⟨Z983,Z4706,Z983,Z983⟩,⟨Z1961,Z5595,Z1961,Z1961⟩,⟨Z2777,(R (R Z6464 u24 24) u88 88),Z2777,Z2777⟩,Z3559⟩,⟨⟨(R Z1197 u88 88),(R Z4848 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2241 u75 75),Z5689,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2949,(R Z6712 u64 64),Z2949,Z2949⟩,Z3799⟩⟩,⟨⟨⟨Z244,Z4330,Z244,Z244⟩,⟨(R u93 Z1498 93),Z5376,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),Z5797,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3089,(R (R Z7510 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4517,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1788 u39 39),(R (R Z5486 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2662,(R (R Z6122 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3327,Z7746,Z3327,Z3327⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4794 u8 8),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2047,(R (R Z5617 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2815,(R Z6500 u92 92),Z2815,Z2815⟩,Z3615⟩,⟨⟨Z1304,(R Z4872 u8 8),Z1304,Z1304⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z5709 u39 39) u103 103),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2982,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2982,Z2982⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1321,(R (R (R Z4877 u8 8) u39 39) u103 103),Z1321,Z1321⟩,⟨(R u45 Z2307 45),Z5716,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2988,(R (R (R Z6827 u24 24) u68 68) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u14 Z265 14),Z4350,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1504 29),Z5381,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2522,Z5810,Z2522,Z2522⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4529,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),Z5498,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2670,(R Z6196 u74 74),Z2670,Z2670⟩,⟨Z3339,(R Z7767 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4799 u8 8),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R Z2056 u8 8),(R (R Z5626 u39 39) u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2828,(R (R Z6531 u64 64) u92 92),Z2828,Z2828⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3989 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1368,(R Z4899 u8 8),Z1368,Z1368⟩,⟨(R u109 Z2328 109),Z5732,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,(R Z6860 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z314 15),Z4410,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1568 29),Z5402,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z5845,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3207 u94 94),(R (R (R Z7640 u24 24) u88 88) u92 92),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z920,Z4594,Z920,Z920⟩,⟨(R Z1843 u44 44),Z5529,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2731,Z6350,Z2731,Z2731⟩,⟨Z3451,(R Z7842 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z1105,(R Z4816 u8 8),Z1105,Z1105⟩,⟨(R u109 Z2110 109),Z5651,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6572,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨Z88,(R Z4037 u8 8),Z88,Z88⟩,⟨(R Z1412 u75 75),Z5340,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2435,Z5749,Z2435,Z2435⟩,⟨Z3038,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u80 Z1642 80),Z5424,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2602 113),Z5872,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3292,(R (R Z7673 u24 24) u88 88),Z3292,Z3292⟩⟩,⟨⟨Z959,Z4666,Z959,Z959⟩,⟨(R u109 Z1905 109),(R (R Z5564 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6440,Z2763,Z2763⟩,Z3505⟩,⟨⟨Z1164,(R Z4836 u8 8),Z1164,Z1164⟩,⟨(R u108 Z2176 108),Z5670,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u49 Z2895 49),Z6664,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4284 u39 39) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1476 29),Z5359,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),Z5782,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3067,(R (R Z7387 u64 64) u75 75),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4497,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1749,(R (R Z5456 u39 39) u103 103),Z1749,Z1749⟩,⟨Z2647,(R (R Z6027 u64 64) u68 68),Z2647,Z2647⟩,⟨Z3314,(R Z7706 u92 92),Z3314,Z3314⟩⟩,⟨⟨Z989,Z4726,Z989,Z989⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨Z2782,(R (R Z6478 u24 24) u88 88),Z2782,Z2782⟩,Z3569⟩,⟨⟨(R u29 Z1255 29),(R Z4857 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2274 108),Z5696,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2959,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z2959,Z2959⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1328,(R (R (R Z4881 u8 8) u39 39) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R (R Z6833 u68 68) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z277,Z4358,Z277,Z277⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5387,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2526 49),(R (R Z5819 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7576 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4542,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨Z2674,(R (R Z6232 u64 64) u74 74),Z2674,Z2674⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4803 u8 8),(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2070,(R (R Z5630 u39 39) u103 103),Z2070,Z2070⟩,⟨(R Z2836 u103 103),Z6538,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4001 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,(R Z4903 u8 8),Z1376,Z1376⟩,⟨(R u109 Z2363 109),Z5736,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3017,(R (R Z6873 u64 64) u68 68),Z3017,Z3017⟩⟩,⟨⟨Z332,Z4425,Z332,Z332⟩,⟨(R u93 Z1583 93),Z5409,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2558 113),Z5853,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3232 u64 64),(R (R Z7644 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z924,(R (R Z4621 u39 39) u103 103),Z924,Z924⟩,⟨Z1847,Z5535,Z1847,Z1847⟩,⟨Z2738,(R Z6360 u92 92),Z2738,Z2738⟩,Z3456⟩,⟨⟨(R Z1117 u24 24),(R Z4820 u8 8),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2122 109),(R (R Z5655 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z6596,Z2871,Z2871⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4045 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1418,Z5345,Z1418,Z1418⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5753 u39 39) u103 103),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3044,(R Z7257 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z466 14),Z4469,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5435 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z5980 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3298,(R (R Z7678 u24 24) u88 88),Z3298,Z3298⟩⟩,⟨⟨Z969,Z4683,Z969,Z969⟩,⟨Z1936,Z5578,Z1936,Z1936⟩,⟨Z2770,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2770,Z2770⟩,Z3525⟩,⟨⟨(R Z1171 u24 24),(R Z4840 u8 8),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2209,Z5679,Z2209,Z2209⟩,⟨(R u113 Z2927 113),Z6680,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4302,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1491 93),Z5364,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),Z5786,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7502 u24 24) u88 88),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4504,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1760,Z5460,Z1760,Z1760⟩,⟨Z2651,(R (R Z6054 u24 24) u88 88),Z2651,Z2651⟩,⟨Z3318,(R (R Z7731 u64 64) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z997,(R Z4786 u8 8),Z997,Z997⟩,⟨Z1974,Z5605,Z1974,Z1974⟩,⟨Z2786,(R (R Z6486 u24 24) u88 88),Z2786,Z2786⟩,Z3581⟩,⟨⟨Z1278,(R Z4861 u8 8),Z1278,Z1278⟩,⟨(R u108 Z2280 108),Z5700,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2965,(R (R Z6771 u68 68) u75 75),Z2965,Z2965⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1342,(R Z4887 u8 8),Z1342,Z1342⟩,⟨(R u109 Z2319 109),Z5724,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2996,(R Z6842 u68 68),Z2996,Z2996⟩⟩,⟨⟨Z289,Z4366,Z289,Z289⟩,⟨(R u29 Z1554 29),(R (R Z5391 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3158,(R Z7611 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4551,Z883,Z883⟩,⟨Z1825,Z5507,Z1825,Z1825⟩,⟨Z2678,(R (R Z6252 u75 75) u92 92),Z2678,Z2678⟩,⟨Z3382,(R Z7795 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z1065,(R Z4808 u8 8),Z1065,Z1065⟩,⟨Z2076,Z5640,Z2076,Z2076⟩,⟨Z2840,Z6552,Z2840,Z2840⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4013 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1383,Z5317,Z1383,Z1383⟩,⟨(R u45 Z2385 45),Z5740,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3026,(R Z6903 u74 74),Z3026,Z3026⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4434,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z1604 u79 79),Z5413,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2578 49),Z5861,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3242,(R (R Z7652 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z930,(R (R Z4637 u39 39) u103 103),Z930,Z930⟩,⟨(R u108 Z1855 108),Z5541,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2747,(R (R Z6404 u24 24) u88 88),Z2747,Z2747⟩,Z3463⟩,⟨⟨Z1140,(R Z4825 u8 8),Z1140,Z1140⟩,⟨Z2156,Z5659,Z2156,Z2156⟩,⟨Z2878,Z6606,Z2878,Z2878⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4258,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1426,Z5351,Z1426,Z1426⟩,⟨(R u108 Z2478 108),(R (R Z5762 u39 39) u103 103),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3048,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3048,Z3048⟩⟩,⟨⟨(R Z483 u12 12),Z4478,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3304,(R (R Z7683 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨Z979,Z4698,Z979,Z979⟩,⟨(R Z1945 u46 46),Z5592,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2774,(R (R Z6458 u24 24) u88 88),Z2774,Z2774⟩,Z3538⟩,⟨⟨Z1193,(R Z4845 u8 8),Z1193,Z1193⟩,⟨(R u108 Z2217 108),(R (R Z5685 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2942,Z6704,Z2942,Z2942⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1495 93),Z5373,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3083,(R (R Z7507 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4511,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨Z2659,Z6092,Z2659,Z2659⟩,⟨Z3323,(R Z7740 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z1004,(R (R (R Z4791 u8 8) u39 39) u103 103),Z1004,Z1004⟩,⟨Z2041,(R (R Z5609 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2796,(R Z6495 u92 92),Z2796,Z2796⟩,Z3596⟩,⟨⟨(R u93 Z1292 93),(R Z4867 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5706,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2976,(R Z6809 u68 68),Z2976,Z2976⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z4895 u8 8),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3002,(R Z6850 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R Z297 u78 78),Z4386,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1564 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R Z5836 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3195,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z904,Z4573,Z904,Z904⟩,⟨Z1834,(R (R Z5524 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2705,(R Z6280 u75 75),Z2705,Z2705⟩,⟨Z3417,(R Z7816 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4812 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2081 u103 103),Z5646,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2852,(R Z6566 u64 64),Z2852,Z2852⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4019 u8 8) u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1408 u92 92),Z5326,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5745,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3032,(R (R Z6972 u24 24) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u80 Z388 80),Z4449,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5417,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z5867,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R (R Z7661 u24 24) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z934,(R (R Z4647 u39 39) u103 103),Z934,Z934⟩,⟨(R Z1867 u68 68),Z5554,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2752,Z6420,Z2752,Z2752⟩,Z3489⟩,⟨⟨(R Z1146 u94 94),(R (R (R Z4830 u8 8) u39 39) u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2161 u46 46),Z5663,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2889 u88 88),(R Z6626 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4277,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2490 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3052,(R Z7354 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z530 15),Z4491,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1734,Z5450,Z1734,Z1734⟩,⟨Z2639,(R Z6008 u68 68),Z2639,Z2639⟩,⟨Z3309,(R Z7689 u92 92),Z3309,Z3309⟩⟩,⟨⟨Z984,Z4709,Z984,Z984⟩,⟨Z1962,Z5596,Z1962,Z1962⟩,⟨Z2778,(R (R Z6470 u24 24) u88 88),Z2778,Z2778⟩,Z3560⟩,⟨⟨(R Z1198 u88 88),(R Z4850 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u108 Z2269 108),Z5690,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2950,(R (R Z6754 u68 68) u74 74),Z2950,Z2950⟩,Z3801⟩⟩,⟨⟨⟨Z247,Z4334,Z247,Z247⟩,⟨(R (R u93 Z1499 93) u94 94),Z5377,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2517 113),Z5802,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u108 Z3090 108),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4521 u39 39) u103 103),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1789,(R (R Z5487 u39 39) u103 103),Z1789,Z1789⟩,⟨Z2663,(R Z6180 u74 74),Z2663,Z2663⟩,⟨Z3331,(R Z7747 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4795 u8 8),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5620,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2817,(R Z6512 u92 92),Z2817,Z2817⟩,Z3616⟩,⟨⟨Z1307,(R Z4873 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2289 108),Z5712,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2983,(R (R (R Z6820 u24 24) u68 68) u88 88),Z2983,Z2983⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1322,(R (R (R Z4878 u8 8) u39 39) u103 103),Z1322,Z1322⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z5717 u39 39) u103 103),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z2989,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u14 Z267 14),Z4352,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1505 29),Z5383,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z5811,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7570 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4531,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5499,Z1815,Z1815⟩,⟨Z2671,(R Z6212 u74 74),Z2671,Z2671⟩,⟨Z3351,Z7770,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4800 u8 8),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2067,(R (R Z5627 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2831,(R (R Z6532 u64 64) u92 92),Z2831,Z2831⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z3990 u8 8),Z35,Z35⟩,⟨Z1369,(R Z4900 u8 8),Z1369,Z1369⟩,⟨(R u109 Z2358 109),Z5733,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3011,(R Z6861 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R u15 Z317 15),Z4414,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5403,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2555 113),Z5846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3208 u94 94),(R (R (R Z7641 u24 24) u88 88) u92 92),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z921,Z4604,Z921,Z921⟩,⟨(R Z1844 u44 44),Z5531,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2734,Z6352,Z2734,Z2734⟩,⟨Z3452,(R Z7852 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z1112,(R Z4817 u8 8),Z1112,Z1112⟩,⟨(R u109 Z2115 109),Z5652,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z6578,Z2867,Z2867⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4038 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1414,Z5341,Z1414,Z1414⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5750,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3041,(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u1 Z420 1),Z4465,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5426,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R u113 Z2603 113),(R (R Z5907 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3294,(R (R Z7674 u24 24) u88 88),Z3294,Z3294⟩⟩,⟨⟨Z960,Z4670,Z960,Z960⟩,⟨(R u109 Z1906 109),Z5567,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z6444,Z2764,Z2764⟩,Z3506⟩,⟨⟨Z1167,(R Z4837 u8 8),Z1167,Z1167⟩,⟨(R Z2187 u74 74),Z5671,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u49 Z2908 49),Z6668,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4288,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5360,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2506 113),Z5783,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7396 u64 64) u75 75),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4498,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1755,Z5457,Z1755,Z1755⟩,⟨Z2648,(R (R Z6028 u64 64) u68 68),Z2648,Z2648⟩,⟨Z3315,(R (R Z7711 u64 64) u92 92),Z3315,Z3315⟩⟩,⟨⟨Z991,Z4727,Z991,Z991⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨Z2783,(R (R Z6480 u24 24) u88 88),Z2783,Z2783⟩,Z3570⟩,⟨⟨(R u29 Z1260 29),(R Z4858 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5697,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2961,(R (R (R Z6768 u68 68) u75 75) u92 92),Z2961,Z2961⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1329,(R (R (R Z4882 u8 8) u39 39) u103 103),Z1329,Z1329⟩,⟨(R u109 Z2316 109),Z5721,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2993,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2993,Z2993⟩⟩,⟨⟨Z283,Z4361,Z283,Z283⟩,⟨(R u29 Z1509 29),Z5388,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2527 49),(R (R Z5823 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4543,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5503,Z1821,Z1821⟩,⟨Z2675,(R Z6244 u75 75),Z2675,Z2675⟩,⟨Z3357,Z7785,Z3357,Z3357⟩⟩,⟨⟨Z1042,(R Z4804 u8 8),Z1042,Z1042⟩,⟨Z2072,(R (R Z5631 u39 39) u103 103),Z2072,Z2072⟩,⟨(R Z2837 u103 103),Z6540,(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4002 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,Z5314,Z1380,Z1380⟩,⟨(R Z2381 u78 78),Z5737,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3018,(R (R Z6877 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z347 u79 79),Z4426,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1590 93),Z5410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z5854,Z2575,Z2575⟩,⟨(R Z3234 u64 64),(R (R Z7646 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4629 u39 39) u103 103),Z926,Z926⟩,⟨(R u108 Z1849 108),Z5537,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2742,Z6392,Z2742,Z2742⟩,Z3458⟩,⟨⟨(R Z1119 u24 24),(R Z4822 u8 8),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2128 109),Z5656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R Z6598 u64 64),Z2872,Z2872⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4046 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1420,Z5347,Z1420,Z1420⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5757,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3045,(R (R Z7291 u64 64) u74 74),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z476 14),Z4471,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5438,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3299,(R (R Z7680 u24 24) u88 88),Z3299,Z3299⟩⟩,⟨⟨Z970,Z4691,Z970,Z970⟩,⟨Z1937,Z5580,Z1937,Z1937⟩,⟨Z2771,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2771,Z2771⟩,Z3528⟩,⟨⟨(R Z1172 u24 24),(R (R (R Z4841 u8 8) u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2210 u44 44),(R (R Z5680 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2933 113),(R Z6688 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4306,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1492 93),(R (R Z5365 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),Z5787,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3079,(R (R Z7503 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z742 15),Z4505,(R u15 Z742 15),(R u15 Z742 15)⟩,⟨Z1761,Z5461,Z1761,Z1761⟩,⟨Z2652,(R (R Z6056 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3319,(R (R Z7732 u64 64) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z998,(R Z4787 u8 8),Z998,Z998⟩,⟨Z1975,Z5606,Z1975,Z1975⟩,⟨Z2787,(R (R Z6488 u24 24) u88 88),Z2787,Z2787⟩,Z3589⟩,⟨⟨(R u93 Z1281 93),(R Z4864 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5701,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2968,(R (R Z6773 u68 68) u75 75),Z2968,Z2968⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1354 u74 74) u92 92) u94 94),(R Z4888 u8 8),(R (R (R Z1354 u74 74) u92 92) u94 94),(R (R (R Z1354 u74 74) u92 92) u94 94)⟩,⟨(R u109 Z2320 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,(R Z6846 u68 68),Z2998,Z2998⟩⟩,⟨⟨Z292,Z4370,Z292,Z292⟩,⟨(R u29 Z1555 29),(R (R Z5392 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3180 u64 64),(R Z7622 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4556,Z894,Z894⟩,⟨Z1828,Z5508,Z1828,Z1828⟩,⟨Z2679,(R Z6256 u75 75),Z2679,Z2679⟩,⟨Z3385,(R Z7796 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4809 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2077 u103 103),Z5643,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2841,Z6556,Z2841,Z2841⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4016 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,Z5322,Z1401,Z1401⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5741,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3029,(R (R (R Z6905 u24 24) u74 74) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4442,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1606,Z5414,Z1606,Z1606⟩,⟨(R u49 Z2579 49),Z5863,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3246,(R (R Z7654 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z931,(R (R Z4638 u39 39) u103 103),Z931,Z931⟩,⟨Z1856,Z5546,Z1856,Z1856⟩,⟨Z2748,(R Z6408 u92 92),Z2748,Z2748⟩,Z3465⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R Z4827 u8 8),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5660,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2880,Z6608,Z2880,Z2880⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1428,Z5352,Z1428,Z1428⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5763 u39 39) u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3049,(R (R (R Z7335 u24 24) u75 75) u88 88),Z3049,Z3049⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4481 u39 39) u103 103),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5445,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),(R Z5992 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3305,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3305,Z3305⟩⟩,⟨⟨Z980,Z4702,Z980,Z980⟩,⟨(R Z1950 u46 46),Z5593,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2775,(R (R Z6460 u24 24) u88 88),Z2775,Z2775⟩,Z3540⟩,⟨⟨(R Z1195 u88 88),(R Z4846 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u108 Z2220 108),(R (R Z5686 u39 39) u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2946,(R Z6708 u64 64),Z2946,Z2946⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1496 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z5793 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u108 Z3084 108),(R (R Z7508 u24 24) u88 88),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4512,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1773,(R (R Z5483 u39 39) u103 103),Z1773,Z1773⟩,⟨Z2660,(R Z6100 u64 64),Z2660,Z2660⟩,⟨Z3325,Z7742,Z3325,Z3325⟩⟩,⟨⟨Z1005,(R Z4792 u8 8),Z1005,Z1005⟩,⟨Z2042,Z5613,Z2042,Z2042⟩,⟨Z2802,(R Z6496 u92 92),Z2802,Z2802⟩,Z3613⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z4868 u8 8) u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5707,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2978,(R (R Z6817 u64 64) u68 68),Z2978,Z2978⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1359 u74 74) u92 92) u94 94),(R Z4896 u8 8),(R (R (R Z1359 u74 74) u92 92) u94 94),(R (R (R Z1359 u74 74) u92 92) u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3003,(R Z6854 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R Z298 u78 78),Z4394,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5398,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2551 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3198,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3198,Z3198⟩⟩,⟨⟨Z906,Z4588,Z906,Z906⟩,⟨Z1837,Z5525,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R Z6284 u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3418,(R Z7817 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4813 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2082,Z5647,Z2082,Z2082⟩,⟨(R Z2861 u64 64),(R Z6567 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4020 u8 8) u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5327,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2411 109),Z5746,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3034,(R (R Z6976 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z394 80),Z4450,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5419,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2589 49),Z5868,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3261,(R (R Z7662 u24 24) u88 88),Z3261,Z3261⟩⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨Z1871,(R (R Z5559 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2754,Z6428,Z2754,Z2754⟩,Z3495⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z4831 u8 8),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5664 u39 39) u103 103),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z2890 u88 88),(R Z6628 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩,Z3759⟩⟩,⟨⟨⟨Z151,Z4278,Z151,Z151⟩,⟨(R u29 Z1469 29),Z5356,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2493 49),Z5779,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3054,(R Z7356 u75 75),Z3054,Z3054⟩⟩,⟨⟨(R u15 Z531 15),Z4492,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1735,Z5451,Z1735,Z1735⟩,⟨Z2644,(R Z6016 u68 68),Z2644,Z2644⟩,⟨Z3310,(R Z7691 u92 92),Z3310,Z3310⟩⟩,⟨⟨Z985,Z4710,Z985,Z985⟩,⟨Z1963,Z5597,Z1963,Z1963⟩,⟨Z2779,(R (R Z6472 u24 24) u88 88),Z2779,Z2779⟩,Z3563⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z4851 u8 8) u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2270 108),Z5691,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2952,(R (R Z6755 u68 68) u74 74),Z2952,Z2952⟩,Z3810⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4336,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1501 29),Z5378,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),Z5807,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u108 Z3092 108),(R Z7516 u92 92),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4524 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1791 u39 39),Z5489,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2665,(R (R (R Z6186 u24 24) u74 74) u88 88),Z2665,Z2665⟩,⟨Z3333,Z7757,Z3333,Z3333⟩⟩,⟨⟨(R Z1014 u24 24),(R Z4796 u8 8),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5622,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2818,(R Z6520 u92 92),Z2818,Z2818⟩,Z3617⟩,⟨⟨Z1310,(R Z4874 u8 8),Z1310,Z1310⟩,⟨(R u45 Z2302 45),Z5713,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,(R (R (R Z6821 u24 24) u68 68) u88 88),Z2984,Z2984⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1323,(R (R (R Z4879 u8 8) u39 39) u103 103),Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z5718,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R (R Z6829 u68 68) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R Z270 u8 8),Z4354,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5385,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2524 49),Z5813,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7572 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4539,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1817 u103 103),Z5500,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2672,(R Z6216 u74 74),Z2672,Z2672⟩,⟨Z3352,Z7773,Z3352,Z3352⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4801 u8 8),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2068,(R (R Z5628 u39 39) u103 103),Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z6534,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3994 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,(R Z4901 u8 8),Z1370,Z1370⟩,⟨(R u109 Z2360 109),Z5734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3012,(R (R Z6862 u64 64) u68 68),Z3012,Z3012⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4418,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1580 93),Z5407,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z5851,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3209 u94 94),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z922,Z4610,Z922,Z922⟩,⟨Z1845,Z5532,Z1845,Z1845⟩,⟨Z2736,(R (R Z6354 u24 24) u88 88),Z2736,Z2736⟩,Z3454⟩,⟨⟨Z1114,(R (R (R Z4818 u8 8) u39 39) u103 103),Z1114,Z1114⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2868,Z6580,Z2868,Z2868⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4041 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1415,Z5342,Z1415,Z1415⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5751,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3042,(R Z7248 u74 74),Z3042,Z3042⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4466,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5428,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z5964 u68 68) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3295,(R (R Z7676 u24 24) u88 88),Z3295,Z3295⟩⟩,⟨⟨Z967,Z4671,Z967,Z967⟩,⟨(R Z1920 u103 103),Z5572,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R Z6448 u64 64),Z2768,Z2768⟩,Z3512⟩,⟨⟨(R Z1169 u24 24),(R Z4838 u8 8),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R (R Z5672 u39 39) u103 103),Z2189,Z2189⟩,⟨Z2916,(R Z6670 u64 64),Z2916,Z2916⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4293,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1489 93),Z5361,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),Z5784,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7489 u24 24) u88 88),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4501,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨Z2649,(R Z6035 u74 74),Z2649,Z2649⟩,⟨Z3316,(R (R Z7722 u64 64) u92 92),Z3316,Z3316⟩⟩,⟨⟨Z992,Z4730,Z992,Z992⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨Z2784,(R (R Z6482 u24 24) u88 88),Z2784,Z2784⟩,Z3572⟩,⟨⟨(R u29 Z1261 29),(R Z4859 u8 8),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5698,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2962,(R (R Z6769 u68 68) u75 75),Z2962,Z2962⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1330,(R Z4885 u8 8),Z1330,Z1330⟩,⟨(R u109 Z2317 109),Z5722,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2994,(R Z6839 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z285,Z4362,Z285,Z285⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5389,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2528 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7587 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4545,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨Z2676,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2676,Z2676⟩,⟨Z3359,(R Z7786 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4805 u8 8) u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2073,Z5633,Z2073,Z2073⟩,⟨(R Z2838 u103 103),Z6546,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4005 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1381,Z5315,Z1381,Z1381⟩,⟨Z2382,Z5738,Z2382,Z2382⟩,⟨Z3021,(R (R Z6882 u64 64) u68 68),Z3021,Z3021⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4427,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1592 93),Z5411,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2576 49),Z5855,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3235 u64 64),(R (R Z7649 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4631 u39 39) u103 103),Z927,Z927⟩,⟨Z1850,Z5539,Z1850,Z1850⟩,⟨Z2745,(R Z6399 u64 64),Z2745,Z2745⟩,Z3460⟩,⟨⟨Z1127,(R Z4823 u8 8),Z1127,Z1127⟩,⟨Z2133,Z5657,Z2133,Z2133⟩,⟨Z2874,(R Z6599 u64 64),Z2874,Z2874⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4047 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1422,Z5348,Z1422,Z1422⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5758,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3046,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z477 14),Z4475,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3301,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3301,Z3301⟩⟩,⟨⟨Z971,Z4693,Z971,Z971⟩,⟨Z1940,Z5587,Z1940,Z1940⟩,⟨Z2772,(R (R Z6454 u24 24) u88 88),Z2772,Z2772⟩,Z3531⟩,⟨⟨(R Z1173 u24 24),(R Z4842 u8 8),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z5682 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2934 113),Z6692,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4310,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1493 93),Z5368,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),Z5788,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,(R (R Z7504 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4506,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1762,Z5462,Z1762,Z1762⟩,⟨Z2653,(R Z6058 u92 92),Z2653,Z2653⟩,⟨Z3320,Z7733,Z3320,Z3320⟩⟩,⟨⟨Z999,(R Z4789 u8 8),Z999,Z999⟩,⟨Z1976,Z5607,Z1976,Z1976⟩,⟨Z2791,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2791,Z2791⟩,Z3591⟩,⟨⟨(R u93 Z1286 93),(R Z4865 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2282 108),Z5704,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2970,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2970,Z2970⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4889 u8 8),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2999,(R (R Z6847 u64 64) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R Z294 u78 78),Z4373,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5394 u39 39) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2532 49),(R (R Z5832 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7633 u24 24) u88 88) u92 92),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z896,(R (R Z4560 u39 39) u103 103),Z896,Z896⟩,⟨Z1830,(R (R Z5513 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2680,(R Z6272 u75 75),Z2680,Z2680⟩,⟨Z3412,Z7806,Z3412,Z3412⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4810 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2078 u103 103),Z5644,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2843,Z6560,Z2843,Z2843⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4017 u8 8) u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1404,Z5324,Z1404,Z1404⟩,⟨(R u45 Z2394 45),Z5742,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3030,(R (R Z6947 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z381 80),Z4443,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5415,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),Z5864,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3258,(R (R Z7657 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z932,(R (R Z4642 u39 39) u103 103),Z932,Z932⟩,⟨(R u108 Z1858 108),Z5548,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2749,Z6412,Z2749,Z2749⟩,Z3467⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z4828 u8 8),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5661,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2883,Z6612,Z2883,Z2883⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4266,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1431,Z5353,Z1431,Z1431⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5764 u39 39) u103 103),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3050,(R (R (R Z7337 u24 24) u75 75) u88 88),Z3050,Z3050⟩⟩,⟨⟨(R u15 Z525 15),Z4486,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1712,(R (R Z5446 u39 39) u103 103),Z1712,Z1712⟩,⟨Z2628,(R Z5996 u68 68),Z2628,Z2628⟩,⟨Z3306,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z981,Z4705,Z981,Z981⟩,⟨Z1951,Z5594,Z1951,Z1951⟩,⟨Z2776,(R (R Z6462 u24 24) u88 88),Z2776,Z2776⟩,Z3555⟩,⟨⟨(R Z1196 u88 88),(R Z4847 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u108 Z2223 108),Z5688,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2947,(R Z6711 u64 64),Z2947,Z2947⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4325,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1497 93),Z5375,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z5795 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u108 Z3086 108),(R (R Z7509 u24 24) u88 88),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4515,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1787 u39 39),(R (R Z5485 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2661,Z6118,Z2661,Z2661⟩,⟨Z3326,Z7745,Z3326,Z3326⟩⟩,⟨⟨Z1009,(R Z4793 u8 8),Z1009,Z1009⟩,⟨Z2044,Z5615,Z2044,Z2044⟩,⟨Z2805,(R Z6499 u92 92),Z2805,Z2805⟩,Z3614⟩,⟨⟨(R u93 Z1299 93),(R Z4869 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5708,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2979,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2979,Z2979⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1360,(R Z4897 u8 8),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,(R (R Z6855 u64 64) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R Z299 u78 78),Z4401,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u29 Z1566 29),Z5399,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z5838,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3205,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z907,(R (R Z4590 u39 39) u103 103),Z907,Z907⟩,⟨(R Z1839 u44 44),Z5526,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2714 113),(R Z6286 u75 75),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3424,(R Z7839 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z1095,(R Z4814 u8 8),Z1095,Z1095⟩,⟨(R u45 Z2084 45),Z5649,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6568 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4022 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5330,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2420 109),Z5747,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3035,(R (R Z7083 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4454,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5420,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),Z5869,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3263,(R (R Z7663 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z941,Z4662,Z941,Z941⟩,⟨(R u45 Z1879 45),(R (R Z5561 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2757,Z6432,Z2757,Z2757⟩,Z3498⟩,⟨⟨Z1148,(R Z4834 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2164 108),Z5668,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2891 u88 88),Z6656,(R Z2891 u88 88),(R Z2891 u88 88)⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4280,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u29 Z1472 29),Z5357,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2497 49),Z5780,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3056,(R Z7371 u75 75),Z3056,Z3056⟩⟩,⟨⟨(R Z536 u12 12),Z4493,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨Z2645,(R Z6020 u68 68),Z2645,Z2645⟩,⟨Z3311,(R (R Z7696 u64 64) u92 92),Z3311,Z3311⟩⟩,⟨⟨Z986,Z4714,Z986,Z986⟩,⟨Z1966,Z5598,Z1966,Z1966⟩,⟨Z2780,(R (R Z6474 u24 24) u88 88),Z2780,Z2780⟩,Z3564⟩,⟨⟨Z1200,(R Z4852 u8 8),Z1200,Z1200⟩,⟨(R u108 Z2271 108),Z5693,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2953,(R (R Z6756 u68 68) u74 74),Z2953,Z2953⟩,Z3811⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4338 u39 39) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1502 29),Z5379,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z5808,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u108 Z3095 108),(R (R Z7521 u64 64) u92 92),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4525,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R Z1812 u103 103),Z5494,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2667,(R (R (R Z6188 u24 24) u74 74) u88 88),Z2667,Z2667⟩,⟨Z3335,(R Z7758 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z1019,(R Z4797 u8 8),Z1019,Z1019⟩,⟨(R (R Z2054 u8 8) u39 39),Z5624,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2820,(R Z6524 u92 92),Z2820,Z2820⟩,Z3618⟩,⟨⟨Z1316,(R Z4875 u8 8),Z1316,Z1316⟩,⟨(R u45 Z2304 45),Z5714,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2985,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2985,Z2985⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28575 ok28575)
