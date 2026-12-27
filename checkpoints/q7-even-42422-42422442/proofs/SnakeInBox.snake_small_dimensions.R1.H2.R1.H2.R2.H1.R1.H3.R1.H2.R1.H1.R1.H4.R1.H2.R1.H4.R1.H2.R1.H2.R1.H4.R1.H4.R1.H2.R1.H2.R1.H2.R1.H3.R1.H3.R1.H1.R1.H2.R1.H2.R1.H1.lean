import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s30705 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3350935) (lf 134151425392676) (lf 548869)) (node (lf 29139809902597) (lf 1144021519950659638) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953575583) (lf 9371909846634584522782) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 138000521805862) (lf 1990851) (lf 1990851))) (node (node (lf 22541666230281) (lf 3277173) (lf 1098975077108449316) (lf 22541666230281)) (node (lf 103915728511141) (lf 783705503087001616) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 9371846803936382615596) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1152999579059339272) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 117660831105048) (lf 8560181064089500958776) (lf 1187857)) (node (lf 64325255864357) (lf 864785690750451736) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7896161326730020814902) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 8781713103371979554824) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279848181766) (lf 139648916504616) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953542169) (lf 98966515908636) (lf 35737953542169) (lf 35737953542169)) (node (lf 1663131) (lf 1130485979371716622) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342663) (lf 15973351534) (lf 1335435)) (node (lf 56628540153895) (lf 14227767363) (lf 56628540153895) (lf 56628540153895)) (node (lf 141300197744825) (lf 954862082686615592) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 138002669371472) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3506557) (lf 828759099599945766) (lf 9597722763)) (node (lf 61026049777679) (lf 8264952072126085890064) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490495625) (lf 9371765740242601426990) (lf 13490495625) (lf 13490495625)) (node (lf 7315726417) (lf 91268592222216) (lf 7315726417) (lf 7315726417))) (node (node (lf 114910844559501) (lf 10469531676) (lf 8707908146763358076998) (lf 114910844559501)) (node (lf 103915996881045) (lf 864790088797028376) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 9371954901322555981888) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105529) (lf 6789140486433576091660) (lf 2105529) (lf 2105529))) (node (node (lf 31337759301653) (lf 810743601377476654) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 139648446742556) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 10403102742) (lf 6510338079) (lf 6510338079)) (node (lf 3440925) (lf 91269531746326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 129755526299716) (lf 9463472261)) (node (lf 57727112241189) (lf 1008923977362178134) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 954873077803057192) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 1130531062973005892) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 10939924496) (lf 9076734924254977064998) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 8265105194513416765456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 8265105211006091182126) (lf 14027382927) (lf 14027382927)) (node (lf 7852679253) (lf 792724803009429512) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 1153056760509939822) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 954873077803057176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 1130484879457419272) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358953199) (lf 17181032462) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10478164998020038606860) (lf 1144009973803499566) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 8264916051025648255006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 13154607172) (lf 193520556818524) (lf 193520556818524)) (node (lf 3260711) (lf 8560027923010472411158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 135255768875116) (lf 2617368583)) (node (lf 11745468587) (lf 1143993478645219344) (lf 11745468587) (lf 11745468587)) (node (lf 12027664485213765386246) (lf 8264925065921484406828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 128108541542600) (lf 1130533262801600592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961448974183116652550) (lf 107214061027352) (lf 1044943977013116998) (lf 9961448974183116652550)) (node (lf 3691421747) (lf 10603446296) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 117659824472116) (lf 53331750363153) (lf 53331750363153)) (node (lf 65427854778423) (lf 8707691939896383438856) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 810733704834072708) (lf 1144021518340046878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322647) (lf 9371657643955939688476) (lf 135802505322647) (lf 135802505322647)) (node (lf 778323) (lf 1130533257969762312) (lf 778323) (lf 778323)) (node (lf 3195139) (lf 1153049057485979662) (lf 3195139) (lf 3195139))) (node (node (lf 999886538786652302) (lf 1144013269854871604) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 8264961087021922041886) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 16510050422) (lf 876611) (lf 876611)) (node (lf 3473717) (lf 8560226081394077073430) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 101166210285606) (lf 286739)) (node (lf 88255274414894044026257412) (lf 13087801408) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1008900880973791272) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 8707691955289546227748) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 900799095143464976) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874249) (lf 139649520484396) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324271) (lf 7674512142180183867400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 139648916504600) (lf 8707908139066776682552) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 963864884028997656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 9371954895824997842998) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249001705) (lf 6051171644292049518604) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616408) (lf 8264961085922410414108) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794717) (lf 9932333076) (lf 794717) (lf 794717)) (node (lf 3408145) (lf 7674674278363839266836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 107764488110136) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 14362001475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 864791188308672552) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 1130511270958104632) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3408255) (lf 1098975077242667046) (lf 1155085)) (node (lf 11142328850567594852366) (lf 7896026197850478526480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035209) (lf 7896071250339426730030) (lf 128107132035209) (lf 128107132035209)) (node (lf 202317388120144) (lf 108860778528776) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 7674638247921714299016) (lf 1144021518205829148) (lf 1153049061915164752) (lf 7674638247921714299016)) (node (lf 9002857885867424759956) (lf 1008905279020367896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 139651399532616) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 9076536751577721241612) (lf 2056435) (lf 2056435))) (node (node (lf 1261021641035644936) (lf 864786796906020910) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 9371954881531346681884) (lf 1548467) (lf 1548467)) (node (lf 1843423) (lf 1130531059885998102) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 108861718052886) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 127556637229126) (lf 10000375941)) (node (lf 31338833158153) (lf 1144037459110920259) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 14227767336) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1107993268392067099) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907479523466) (lf 1008895936393117712) (lf 1153051258119880742) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 783712100156669976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13624729743) (lf 100067638165556) (lf 13624729743) (lf 13624729743)) (node (lf 7852433461) (lf 8707610875103090622472) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465171) (lf 900827138461597726) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 15033171992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761493) (lf 738675560167014408) (lf 1761493) (lf 1761493)) (node (lf 9445881521099734106334) (lf 7305649321597894688782) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990878240020267148) (lf 878301994975412276) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 7895990176750040891422) (lf 4362575901) (lf 4362575901)) (node (lf 15101321425) (lf 16845946950) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 7674593214670058078230) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 135256305746036) (lf 4765048839)) (node (lf 15772016811) (lf 7084252365015470014480) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 8264952087519248678956) (lf 14430052551) (lf 14430052551)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 100066497314840) (lf 140751448440912) (lf 87420906365063)) (node (lf 12282405043) (lf 95660598951960) (lf 12282405043) (lf 12282405043)) (node (lf 14027399313) (lf 9371954894725486215220) (lf 14027399313) (lf 14027399313)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087519248516) (lf 107214061027368) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 10469310492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 140754333794312) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 1153003977911222292) (lf 3293443) (lf 3293443))) (node (node (lf 303139) (lf 878307492667850806) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7896071241543333707806) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 2097403) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 8707908120375079010326) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 135251071254566) (lf 1204357)) (node (lf 810742502000967812) (lf 1008911876090257472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1581121) (lf 11677319208) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 1071947981182058534) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174032212100) (lf 3449251) (lf 8781532974780047196196) (lf 79174032212100)) (node (lf 8707709976289488486564) (lf 1143993478645350416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 110514274869385) (lf 9371909854331165917228) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 82472499068936) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023080250834952) (lf 878288799225069596) (lf 1153030369411907652) (lf 1225023080250834952)) (node (lf 101716973740181) (lf 819750793317302296) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 117660629778496) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 6789077436038792790028) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782145159) (lf 13087637548) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 8265006121918684200988) (lf 12953526455) (lf 12953526455)) (node (lf 761885) (lf 1130504671472320532) (lf 761885) (lf 761885)) (node (lf 3162391) (lf 8560172037099036901396) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 129754720993336) (lf 2483101701)) (node (lf 127005875364007) (lf 17046683683) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 963870381587218472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 1130533261190987832) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888517) (lf 3539327) (lf 8560118003799113007142) (lf 24740957888517)) (node (lf 105015240155303) (lf 9371810759746200797200) (lf 105015240155303) (lf 105015240155303)) (node (lf 1486246156182241290) (lf 9371846805035894243374) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7986896947) (lf 135249057988616) (lf 7986896947) (lf 7986896947))) (node (node (lf 1204243) (lf 783715955963707422) (lf 1153052360450097232) (lf 1204243)) (node (lf 1499191) (lf 1008906378532012056) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 123159664394326) (lf 14430134471) (lf 14430134471)) (node (lf 208914457788476) (lf 792716007318929422) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 237595) (lf 11677491246) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 10603528222) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 16845668388) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 130851950936086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 127557308317776) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 774698303697911824) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 11953940565910645915652) (lf 1008922871206674472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1130531063107223622) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 85766403489816) (lf 1062950678941237304) (lf 17043571204107)) (node (lf 106114751766673) (lf 900805692213133336) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065159878) (lf 7822284277342989189172) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443416757) (lf 891809492369981448) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801155093) (lf 954849988058832926) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 1144031961552699416) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239497) (lf 138000521560072) (lf 15101239497) (lf 15101239497)) (node (lf 9408965512754617893054) (lf 1153011674090078222) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 12080930868) (lf 1302559) (lf 1302559)) (node (lf 499765) (lf 7084360459103108497438) (lf 499765) (lf 499765)) (node (lf 17248821469) (lf 16846225512) (lf 17248821469) (lf 17248821469)) (node (lf 3457325) (lf 7305739397988488773654) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 6789149506826970382372) (lf 13355786375)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503777927) (lf 105564659515436) (lf 15503777927) (lf 15503777927)) (node (lf 893029) (lf 140754334580840) (lf 893029) (lf 893029))) (node (node (lf 11745239183) (lf 107215269134360) (lf 140753327489132) (lf 11745239183)) (node (lf 16308953267) (lf 109955994943512) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 8560181037701221892104) (lf 16577880247) (lf 16577880247))) (node (node (lf 30238650343447) (lf 107215269134376) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 8264916049926136627228) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 138000521592844) (lf 1810587) (lf 1810587)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 954863182198366262) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 7896107270340352737310) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 11812503588) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 13288996934) (lf 1204359)) (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 819754091852234792) (lf 175926223028284) (lf 175926223028284)) (node (lf 6778560549) (lf 140754334040102) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960827576454) (lf 3391869) (lf 8781695104366632828964) (lf 109960827576454)) (node (lf 8707709976289488437388) (lf 95667175669776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 9371756733043346669614) (lf 128106595147913) (lf 128106595147913)) (node (lf 1144045712696983726) (lf 7674521149379438624776) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316511015049) (lf 819740898585133084) (lf 8560226107782356140102) (lf 97316511015049)) (node (lf 103916265447573) (lf 963865983540641816) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295802005) (lf 8265096213702441074752) (lf 14295802005) (lf 14295802005)) (node (lf 2007273) (lf 129751768203276) (lf 2007273) (lf 2007273))) (node (node (lf 963870385950048390) (lf 1008900885470511148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 8265042150715703230492) (lf 499755) (lf 499755)) (node (lf 123160135106716) (lf 1130533258775068692) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408153) (lf 8707800032884510294036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 17181376568) (lf 4630618117)) (node (lf 1035927981061849222) (lf 963886874261880899) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 954868679756480552) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1130538758749208632) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 819744752043212816) (lf 7674737338654227218470) (lf 95118293049483)) (node (lf 131403519221903) (lf 123154966773776) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730827) (lf 139649654702126) (lf 16040730827) (lf 16040730827)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 819744752982736926) (lf 1153051262549065832) (lf 10134659219)) (node (lf 65424767508503) (lf 963875879145439256) (lf 65424767508503) (lf 65424767508503)) (node (lf 14967038103) (lf 9371954912317672259668) (lf 14967038103) (lf 14967038103)) (node (lf 1720444884563640382) (lf 11812323342) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269907) (lf 963865983540813870) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 1144001175226744862) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 2056368) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 792723704437309462) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 135253889826896) (lf 1543577607)) (node (lf 3154485291) (lf 864770297587499024) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 6715398563727063498796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1107994367903711259) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 4496621592) (lf 891820490170613828) (lf 25840603766799)) (node (lf 864788446912544912) (lf 1144000075715018776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978771065127054) (lf 109963242962996) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826975260727) (lf 7231952413996934955016) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108525670547) (lf 1008895937332641822) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 7084261378811794538524) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159665344712) (lf 1130512367248523272) (lf 123159665344712) (lf 123159665344712)) (node (lf 17248821441) (lf 1107982274886811662) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960982613777399822) (lf 1008905283517022260) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 9371756724247253647390) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 16846274670) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 1153022669743390742) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 1153012775078117412) (lf 11208417415)) (node (lf 11068532865973856059404) (lf 86871082516496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 9371810775139363586092) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 1130538762775740532) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671480967) (lf 548888) (lf 7674728341350577111096) (lf 10671480967)) (node (lf 64325255864371) (lf 139646432772120) (lf 64325255864371) (lf 64325255864371)) (node (lf 14295916691) (lf 116560447045686) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8707800026287440527368) (lf 16577781943) (lf 16577781943))) (node (node (lf 47830836371463) (lf 1597480) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953558569) (lf 8264925057125391384604) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 1130531059214909452) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 129752305074196) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 139648580960286) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 114360215797796) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 135250937036836) (lf 155655)) (node (lf 88255274414894044227608610) (lf 12885426211) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114341567) (lf 9371954882630858309662) (lf 17114341567) (lf 17114341567)) (node (lf 1990819) (lf 828753601303609382) (lf 1990819) (lf 1990819))) (node (node (lf 40133852274697) (lf 3309941) (lf 140749300858916) (lf 40133852274697)) (node (lf 97318390243469) (lf 810727101253877776) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 116559775957036) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523735147) (lf 81372987424776) (lf 8523735147) (lf 8523735147))) (node (node (lf 9346855575561) (lf 123156241842200) (lf 8560226100085774745656) (lf 9346855575561)) (node (lf 64325255864341) (lf 900814488306286616) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 8265096208204882935862) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 9003074032256896827400) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84023517546408279781031942) (lf 139651063988264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339638497305) (lf 8264952078723155656732) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956932425629850) (lf 10403037198) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211535) (lf 8560027921910960783380) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3375433) (lf 16376004724) (lf 1597579)) (node (lf 30239724199943) (lf 14228676692) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744817) (lf 963869282075574312) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 138004279984232) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3539325) (lf 936845490657034278) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 9371756716550672252944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 7379562416274619760686) (lf 128106595131529) (lf 128106595131529)) (node (lf 202317522370664) (lf 11812274184) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 114910844559497) (lf 13087506460) (lf 1153049061244076102) (lf 114910844559497)) (node (lf 134702322458773) (lf 900818886352863256) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 116561655005256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1908921) (lf 7231862344203410636812) (lf 1908921) (lf 1908921))) (node (node (lf 31337759301641) (lf 878300895061114926) (lf 31337759301641) (lf 31337759301641)) (node (lf 417835) (lf 7896161312436369653788) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 16845553686) (lf 8523604055) (lf 8523604055)) (node (lf 3473693) (lf 11812388886) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 135253084520516) (lf 10000343173)) (node (lf 31338833174537) (lf 1144031964036055126) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630403) (lf 963880277192015912) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 9664225296) (lf 1153035864956862502) (lf 6346382602072256233604)) (node (lf 8781442908838841073806) (lf 9371954874934276915216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040845521) (lf 9371909855430677545006) (lf 16040845521) (lf 16040845521)) (node (lf 7852679221) (lf 6789149491433807593480) (lf 7852679221) (lf 7852679221))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 963880277192015896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1130485978969063432) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953151) (lf 6125057700878335901710) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 103914386137229) (lf 1144021519413788718) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548349) (lf 6641611579735509680158) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 16845930564) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 8781388851895389683734) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3260771) (lf 17181802604) (lf 4764852231)) (node (lf 11611234443) (lf 702640709391581200) (lf 11611234443) (lf 11611234443)) (node (lf 12027736542807803314182) (lf 7084360466799689891884) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 1130537660848177232) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879765196806) (lf 98966985670680) (lf 140750777352262) (lf 9961448981879765196806)) (node (lf 3691405331) (lf 963857187447488536) (lf 3691405331) (lf 3691405331)) (node (lf 5436416017) (lf 123157382692916) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390102) (lf 1153022668803866632) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 954848892909928580) (lf 94568939094056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 810733698323644444) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1130534357481406472) (lf 778267) (lf 778267)) (node (lf 3219847) (lf 1153052356020912142) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 1144021519816441908) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 9371765731446508404766) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 16846340214) (lf 942147) (lf 942147)) (node (lf 3506485) (lf 8707800033984021921814) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 114360350015526) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 954868679756505152) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 810743593928343592) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 1044926383417786406) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605864921497911300) (lf 3277175) (lf 1153022670682914852) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 9664004112) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101424440460528091144) (lf 7896161321232462676012) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826438291503) (lf 8559955857719852957704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1224988445433233416) (lf 139646432993304) (lf 1153051259327840312) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 1008900880973791256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 109964048269376) (lf 14295916741) (lf 14295916741)) (node (lf 2105591) (lf 6051198665889813790732) (lf 2105591) (lf 2105591))) (node (node (lf 100615985488007) (lf 11543085091) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511025036863824265240) (lf 105563585773596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510321693) (lf 10403086356) (lf 6510321693) (lf 6510321693)) (node (lf 3440913) (lf 1153022669609173012) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3244363) (lf 108863999754296) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 900819985864507432) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1130512370469748792) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3441023) (lf 1107982276497424422) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 8264961079325340647440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15638012041) (lf 8265006131814288850990) (lf 15638012041) (lf 15638012041)) (node (lf 7986913395) (lf 114358336749576) (lf 7986913395) (lf 7986913395))) (node (node (lf 936845489248256140) (lf 89620801191966) (lf 8781713142954398154832) (lf 936845489248256140)) (node (lf 9002839869819446395028) (lf 864791188308672536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 117661971955796) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056427) (lf 1153011673955860492) (lf 2056427) (lf 2056427))) (node (node (lf 1261038683667218452) (lf 900827139535339566) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 774706000279437342) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 140754333909014) (lf 17114603743) (lf 17114603743)) (node (lf 3408159) (lf 114359276273686) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 129755660517446) (lf 11074117765)) (node (lf 57728185999397) (lf 1144037463741677664) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042054213) (lf 14362001448) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257831) (lf 1130538759554515012) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907278172292) (lf 1008885487811190800) (lf 1153052357631524902) (lf 774704907278172292)) (node (lf 106114751783085) (lf 810733698323546136) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040681615) (lf 8264961099116549947444) (lf 16040681615) (lf 16040681615)) (node (lf 13724904574675183108148) (lf 1153012773199069192) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107957927) (lf 17046683672) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255881) (lf 1130493675550572552) (lf 15101255881) (lf 15101255881)) (node (lf 9445881521099734106302) (lf 8560027918612425900046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 990895282651873428) (lf 864790095440904244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 532541) (lf 8264925058224903012382) (lf 532541) (lf 532541)) (node (lf 17248821471) (lf 13959913552) (lf 17248821471) (lf 17248821471)) (node (lf 3309867) (lf 828759098526203926) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 17181868148) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 85771570872336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 7379517379178834346028) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 1130534363923857512) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 100060054863896) (lf 140753059053672) (lf 9731956871)) (node (lf 12148170899) (lf 98959536488472) (lf 12148170899) (lf 12148170899)) (node (lf 15101206673) (lf 105565330604086) (lf 15101206673) (lf 15101206673)) (node (lf 13798732086115580952630) (lf 8707745983091911983112) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1237015) (lf 98966985670696) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 954848888546983964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 90169885884436) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 900827140072210486) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8265006123018195828766) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1153049058022850582) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 17181229094) (lf 1335429)) (node (lf 1026919682631049378) (lf 1144019869408149568) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441187619047702584) (lf 954858784151683112) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 1130534359494672422) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3187075) (lf 9076680879959936892964) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 94567664025616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 9371954890327439704108) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718439) (lf 6789077433839769534472) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724190736521) (lf 774708756574732316) (lf 8560226106682844512324) (lf 79724190736521)) (node (lf 99517816152213) (lf 864786790262095896) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832804037) (lf 123158187999296) (lf 14832804037) (lf 14832804037)) (node (lf 2023609) (lf 90169349013516) (lf 2023609) (lf 2023609))) (node (node (lf 819742003734659206) (lf 954857684640227372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 9371810766343270563868) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1130512368053829652) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7674737328758622568468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 130854232637496) (lf 4630585349)) (node (lf 819750800901554310) (lf 17046986878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231151792) (lf 1008906378532012072) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 1071957876786708536) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652990688889487364) (lf 79169333690384) (lf 8707691956389057855526) (lf 9887652990688889487364)) (node (lf 97318524477583) (lf 109960827043856) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 116559910174766) (lf 1663115) (lf 1663115)) (node (lf 7718199347) (lf 17180983304) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 878297595452440606) (lf 1153056758496673872) (lf 1543675923)) (node (lf 31339772796967) (lf 1144014369366392856) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650899) (lf 139652339056726) (lf 16577650899) (lf 16577650899)) (node (lf 1711431637323710524) (lf 6789077437138304417806) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 253979) (lf 13087653934) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 954849988058611742) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 134150485868566) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 129756331606096) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 783705503086870544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1026937276696404162) (lf 1144030862041055272) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 1130533262130511942) (lf 16577781959) (lf 16577781959))) (node (node (lf 25839664226315) (lf 107212852920344) (lf 1071957878195994680) (lf 25839664226315)) (node (lf 864788446912544912) (lf 10469212184) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999913480043151502) (lf 7896071253637961613364) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1103514964915290292) (lf 936845488643768328) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 29139004465157) (lf 963857187447529502) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 1144037459110920216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843413) (lf 828747552714588168) (lf 1843413) (lf 1843413)) (node (lf 17249067233) (lf 1153012773601722382) (lf 17249067233) (lf 17249067233))) (node (node (lf 10551816850382935736334) (lf 12080144436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 98966650126366) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 15838961772) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 7674674279463350894614) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 7231871364596804927524) (lf 10134610055)) (node (lf 11068316684945203691532) (lf 6641539514444890226704) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8486466154191170060422) (lf 7822284272944942678060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 892973) (lf 1130537662727225452) (lf 892973) (lf 892973))) (node (node (lf 96217938911371) (lf 109955995164696) (lf 1099009162774216814) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 327704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 109963377180726) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 8707754990291166740488) (lf 17114783975) (lf 17114783975))) (node (node (lf 47830836387863) (lf 109955995164712) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 9371720694350722990108) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 108861583835156) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 963870386754863158) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 116558836432926) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 101166076067876) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3227975) (lf 13960085584) (lf 1335431)) (node (lf 1368103) (lf 963880277192015939) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 864790088797028392) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906709733) (lf 138001058758712) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960827576452) (lf 3416479) (lf 9076843009546522525732) (lf 109960827576452)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 100067235512366) (lf 14027399365) (lf 14027399365)) (node (lf 7449976937) (lf 8559964864919107715080) (lf 7449976937) (lf 7449976937))) (node (node (lf 114910844559503) (lf 864780749122306076) (lf 8707800060372300988486) (lf 114910844559503)) (node (lf 101716973625493) (lf 1008901980485435416) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416725) (lf 9371900858127027437632) (lf 16443416725) (lf 16443416725)) (node (lf 2007225) (lf 135249326424076) (lf 2007225) (lf 2007225))) (node (node (lf 963870386419851398) (lf 1008900880973979692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499739) (lf 116558702215196) (lf 499739) (lf 499739)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 8707908119275567382548) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 108864805060676) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1008922877850550356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 963875879145439272) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 140754334187576) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 878301992559493136) (lf 8560226090190170095654) (lf 86321394720901)) (node (lf 131403384971407) (lf 139647641436176) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415695) (lf 7896161322331974303790) (lf 14027415695) (lf 14027415695)) (node (lf 16577880243) (lf 8560027915313891016712) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 819741998096760862) (lf 1153052362060709992) (lf 12013707411)) (node (lf 30239992635415) (lf 1008911876090232856) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650887) (lf 9371954913417183887446) (lf 16577650887) (lf 16577650887)) (node (lf 1720444884563509310) (lf 101164599672846) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269899) (lf 963877534318641198) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 12349300792) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 6789140491931134230550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3539297) (lf 17181573200) (lf 2617319431)) (node (lf 7181017131) (lf 9663873040) (lf 7181017131) (lf 7181017131)) (node (lf 1026937276495052932) (lf 95669054717996) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047028777) (lf 1130538759688732742) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750411) (lf 13086556184) (lf 1044942877501489220) (lf 25840603750411)) (node (lf 105564995960976) (lf 783713199668314136) (lf 105564995960976) (lf 105564995960976)) (node (lf 1071978770662473870) (lf 7822320306140008218676) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 65428660084791) (lf 7305739390291907379208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 99516339626117) (lf 1008893184392585246) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 86871887822876) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 1130517864806744072) (lf 778333) (lf 778333)) (node (lf 141304291655872) (lf 1153022669206519822) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 86441664369572064459407374) (lf 1008905279020490804) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 7379517371482252951582) (lf 12953559213) (lf 12953559213)) (node (lf 827459) (lf 16375832692) (lf 827459) (lf 827459)) (node (lf 3277107) (lf 7674728322658879438870) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 828759099465728036) (lf 13355901063)) (node (lf 11068532865973856010252) (lf 7822131135164449013776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906717868) (lf 5534662808028219293704) (lf 15906717868) (lf 15906717868))) (node (node (lf 11745222791) (lf 1597464) (lf 8560172056890246201400) (lf 11745222791)) (node (lf 64324987412517) (lf 783720896249823256) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309215443) (lf 117659958689846) (lf 16309215443) (lf 16309215443)) (node (lf 16577650871) (lf 1153035862943596552) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447049751) (lf 123151745089571) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558553) (lf 9371729701549977747484) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1130533258238197772) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449))) (node (node (lf 29140078370853) (lf 1008906378532118582) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 8265096195010743402526) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130537657895387172) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 127554355527716) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 17181212708) (lf 155659)) (node (lf 88255274378863047984037892) (lf 12886237248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 11543085096) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40134926016521) (lf 3162487) (lf 7231952429390097743908) (lf 40134926016521)) (node (lf 130304007577765) (lf 819734300642836496) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 117659287601196) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735143) (lf 7231790284410349322248) (lf 8523735143) (lf 8523735143))) (node (node (lf 44531361898509) (lf 123151745310744) (lf 8707800052675719594040) (lf 44531361898509)) (node (lf 64324987297813) (lf 11543085080) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 8265105215404137693238) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17249001717) (lf 1153051256106614792) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953443865) (lf 9371756723147742019612) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810525) (lf 16845488142) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 7674593213570546450452) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424585) (lf 16510222454) (lf 1335443)) (node (lf 56628540203047) (lf 14362001443) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 1008905279020367912) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676933) (lf 138004548419692) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 3359103) (lf 1044931881714122790) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15638077641) (lf 105564793733166) (lf 15638077641) (lf 15638077641)) (node (lf 202317522370640) (lf 101164197019656) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 792713258540826760) (lf 963856087936163868) (lf 8707908152260916215888) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 12080021528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 117661166649416) (lf 1761367) (lf 1761367)) (node (lf 1153056760913526968) (lf 7305649320498383061004) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759285257) (lf 819750800632234030) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 8265096193911231774748) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 1130494776001740822) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 101165136543766) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 17181474884) (lf 11074084997)) (node (lf 57728185999399) (lf 1144031966183538774) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663171) (lf 1008916274136809512) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1130534361507938372) (lf 16040927463) (lf 16040927463))) (node (node (lf 702640716170477700) (lf 13087408144) (lf 8707908129171172032550) (lf 702640716170477700)) (node (lf 8781505959783715651726) (lf 85764591550488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 9371954891426951331886) (lf 16040730767) (lf 16040730767)) (node (lf 7852564565) (lf 7674593206973476683784) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 900806791724818462) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 14227767320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 10402988040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358887615) (lf 6789140487533087719438) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 121506572181645) (lf 819754099167117364) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575925) (lf 95668115193886) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 13288128539) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 792724803948953622) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 135255903092846) (lf 2617434119)) (node (lf 15772000427) (lf 6346382602065745772560) (lf 15772000427) (lf 15772000427)) (node (lf 98531217821732469624815622) (lf 98967589650476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 140751448268880) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 98960543219736) (lf 1098992670099800144) (lf 87420906365067)) (node (lf 7717969971) (lf 1008893184392282136) (lf 7717969971) (lf 7717969971)) (node (lf 6510223377) (lf 139650057355316) (lf 6510223377) (lf 6510223377)) (node (lf 13798732086116386390070) (lf 7305793433487435923464) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 954862087519248530) (lf 107213926793256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 864776894657396764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 679963) (lf 1130537656016338952) (lf 679963) (lf 679963)) (node (lf 3227907) (lf 82473304375316) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459918) (lf 864791194952532022) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864795044384964764) (lf 7379562407478526738462) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 548899) (lf 2097179) (lf 548899) (lf 548899)) (node (lf 3522869) (lf 8781587010278994346006) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 127554489745446) (lf 1106053)) (node (lf 125906229502117) (lf 963875884313002048) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 864786790262095912) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 1130531060959739942) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869319544422404) (lf 3309943) (lf 7305793448880598712356) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 954842291477217296) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 8265096202707324796972) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718443) (lf 8707529810309797806088) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080250851340) (lf 139651063988248) (lf 7674737355146901635140) (lf 1225023080250851340)) (node (lf 93091568025198314593222676) (lf 1144008871808172056) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916693) (lf 8265042170506912530496) (lf 14295916693) (lf 14295916693)) (node (lf 17249001657) (lf 82472767504396) (lf 17249001657) (lf 17249001657))) (node (node (lf 118208171532423) (lf 11544059948) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 7822284264148849655836) (lf 106115288719541) (lf 106115288719541)) (node (lf 761941) (lf 16845537300) (lf 761941) (lf 761941)) (node (lf 3457297) (lf 7305793440084505690132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3293515) (lf 114361557975096) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 12214255656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 1044936279022436408) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 3473791) (lf 140749300875302) (lf 15944059559941)) (node (lf 97318524510375) (lf 7379562399781945344016) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560226109437932765320) (lf 109962840309806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852679219) (lf 127552476479496) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845489248256136) (lf 86865915215902) (lf 9003074071839315427408) (lf 936845489248256136)) (node (lf 9002857884217955877012) (lf 12214255640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 123159530176596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 208914994790460) (lf 82472901722126) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1261038683667218440) (lf 11677319203) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548443) (lf 783713199668396062) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 11006148635) (lf 15101321375) (lf 15101321375)) (node (lf 3440927) (lf 127553416003606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 135253218738246) (lf 13221601413)) (node (lf 57727112224777) (lf 702640708586242064) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940559313576148996) (lf 15033172008) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577847527) (lf 140754334285892) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907479523460) (lf 1008913528579162128) (lf 936849889374634040) (lf 774704907479523460)) (node (lf 97318524526737) (lf 819740897712504856) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966907023) (lf 9371765743541136310324) (lf 14966907023) (lf 14966907023)) (node (lf 16443662517) (lf 828759097586679816) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091751) (lf 1008922871206674456) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843415) (lf 747682759421771784) (lf 1843415) (lf 1843415)) (node (lf 9445881521099733975230) (lf 8707601871202370748430) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 990895282651873420) (lf 864790088998453300) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 9371729702649489375262) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 16846028880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 1107982275423682582) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 17181884534) (lf 10134560903)) (node (lf 1417261) (lf 8264843985735028801552) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 100067101294636) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 1130537662458789992) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 107214597963800) (lf 1071986465498316908) (lf 96217938927759)) (node (lf 16308936883) (lf 100059182333976) (lf 16308936883) (lf 16308936883)) (node (lf 123709085524113) (lf 7822284278442500816950) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783987) (lf 1153029265873731592) (lf 17114783987) (lf 17114783987))) (node (node (lf 17044108140563) (lf 100066497314856) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 1008892084880736284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 10403020812) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 11812372500) (lf 3326211) (lf 3326211))) (node (node (lf 352291) (lf 12215148598) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 9371810767442782191646) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 1153051257046138902) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 12349472824) (lf 1597573)) (node (lf 1026915284114751620) (lf 13422362659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702584) (lf 1008901980485435432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1130537658029604902) (lf 7852564549) (lf 7852564549))) (node (node (lf 900799099506311300) (lf 3219847) (lf 8560181053094384680996) (lf 900799099506311300)) (node (lf 8707709976289488486540) (lf 8264916043329066860560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012103) (lf 98967723868206) (lf 15638012103) (lf 15638012103)) (node (lf 16040911023) (lf 7231799291609604079624) (lf 16040911023) (lf 16040911023))) (node (node (lf 97316511015053) (lf 878296495806578716) (lf 1153035866970128452) (lf 97316511015053)) (node (lf 134702322573477) (lf 11677319192) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832803989) (lf 139650862661696) (lf 14832803989) (lf 14832803989)) (node (lf 17248985321) (lf 11812306956) (lf 17248985321) (lf 17248985321))) (node (node (lf 963857191810515078) (lf 963864884029186092) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 109961632350236) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 1130517865612050452) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 8560181044298291658772) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 134152767569976) (lf 1409392645)) (node (lf 1035927981531652258) (lf 17046683715) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231119024) (lf 900825483422728232) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 1130534360702631992) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 107212047581200) (lf 1153022670817132582) (lf 86321394720907)) (node (lf 131403519221927) (lf 116557896908816) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 117659421818926) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 6125057697579801018376) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422740499) (lf 810734798842003486) (lf 8781713156148537688168) (lf 3422740499)) (node (lf 31339772698647) (lf 12885426200) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134423) (lf 139653010145376) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 8559964868217642598414) (lf 2089087) (lf 2089087))) (node (node (lf 1286299) (lf 954858789453594670) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 963857187447570462) (lf 1564827) (lf 1564827)) (node (lf 2089183) (lf 16845684774) (lf 2089183) (lf 2089183)) (node (lf 3178789) (lf 135249997512726) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3473761) (lf 130855843250256) (lf 1105927)) (node (lf 10920940896786378424328) (lf 810727101253746704) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 954873085387358340) (lf 1008923970718318632) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 1130534361642156102) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204103) (lf 86865915133976) (lf 1107986675215024184) (lf 17043571204103)) (node (lf 105564995961004) (lf 963856087935844376) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071971074081079438) (lf 8265006135112823734324) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2023543) (lf 1044931879700856840) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 6641539521041959993372) (lf 135802102669463) (lf 135802102669463)) (node (lf 1745097) (lf 1130504670667014152) (lf 1745097) (lf 1745097)) (node (lf 17249067201) (lf 828759097989333006) (lf 17249067201) (lf 17249067201))) (node (node (lf 10551960965571011592206) (lf 963877534721294388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 499757) (lf 7896017198347805163550) (lf 499757) (lf 499757)) (node (lf 17248821457) (lf 16846258284) (lf 17248821457) (lf 17248821457)) (node (lf 3408175) (lf 8707691947592964833302) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 11068532865973856059428) (lf 6715326490739862650896) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 15906717924) (lf 140754334613612) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671480971) (lf 286744) (lf 140753461706862) (lf 10671480971)) (node (lf 1482805) (lf 117653515862040) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 7822320307239519846454) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114783959) (lf 1153030365385375752) (lf 17114783959) (lf 17114783959))) (node (node (lf 47832447000599) (lf 327715) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813353) (lf 95667980976156) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827019) (lf 1130512367516958732) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 114359142055956) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 963877534855512118) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 117658348077086) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1130533259848810532) (lf 1990887) (lf 1990887)) (node (lf 3326265) (lf 107763145932836) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597575) (lf 3260743) (lf 15570698344) (lf 1597575)) (node (lf 30239724216359) (lf 14227767331) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 900818886352863272) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443580645) (lf 138001864065092) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3441021) (lf 1153049058962374692) (lf 1006739467)) (node (lf 25841409253391) (lf 7084360451406527102992) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 7822239238048180518958) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976913) (lf 1153003977105915912) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316510998665) (lf 900827138327379996) (lf 9076734941847163109446) (lf 97316510998665)) (node (lf 134702591025317) (lf 1144009971319816216) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 8265105220901695832128) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105577) (lf 17181016076) (lf 2105577) (lf 2105577))) (node (node (lf 7896026205551422750854) (lf 1008913530458210348) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 117658213859356) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130537656821645332) (lf 6510338135) (lf 6510338135)) (node (lf 3375389) (lf 1153051256911921172) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 114362363281476) (lf 4630683653)) (node (lf 31338833174565) (lf 1144030864524427348) (lf 31338833174565) (lf 31338833174565)) (node (lf 614467) (lf 1008911876090232872) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 8707800042780114944038) (lf 95117487743109)) (node (lf 131403384938639) (lf 8265096187314162008080) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966988999) (lf 8265096203806836424750) (lf 14966988999) (lf 14966988999)) (node (lf 9224480056519836713138) (lf 8707601867903835865096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 878301993499017246) (lf 1153052362329145452) (lf 14161191059)) (node (lf 65424633258023) (lf 1144019866924613656) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430036119) (lf 1130480481410842632) (lf 14430036119) (lf 14430036119)) (node (lf 1720444884026638398) (lf 114358739402766) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 1008901984982138926) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 7084324430306089467934) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 16845832248) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 7231862349700968775702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3162467) (lf 135255500439656) (lf 4764803079)) (node (lf 7181033515) (lf 963849490866044944) (lf 7181033515) (lf 7181033515)) (node (lf 1630279) (lf 7822203208151649861676) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 140754334302278) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603750407) (lf 94568939094040) (lf 1062957276011003972) (lf 25840603750407)) (node (lf 105564995944592) (lf 810734797835190296) (lf 105564995944592) (lf 105564995944592)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 69826975162455) (lf 7674674271766769500168) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 117108525670533) (lf 1144003926154002462) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 7895918118056491204636) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 8707800029585975410702) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 1008913530995081268) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559197) (lf 100066161770526) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 16846323828) (lf 942183) (lf 942183)) (node (lf 3375413) (lf 8560172038198548529174) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 1044931881579905060) (lf 13356032135)) (node (lf 97318390292645) (lf 8264852992934283558928) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307833233580) (lf 792711608869699592) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745353871) (lf 116553870237720) (lf 8707746009480191049784) (lf 11745353871)) (node (lf 64324987412501) (lf 810742494416699416) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430134419) (lf 123157516910646) (lf 14430134419) (lf 14430134419)) (node (lf 140204310421687) (lf 8707908112678497615880) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84023517546408279848181778) (lf 123156241842216) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 31339772715033) (lf 7084360458003596869660) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 1130537656284774412) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 135249863294996) (lf 3326217) (lf 3326217))) (node (node (lf 24741763391493) (lf 1144014371850010678) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575607) (lf 9371900839435329765406) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 140754334023716) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 129753378816036) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548875) (lf 3440961) (lf 11812519974) (lf 548875)) (node (lf 88255274414891845003001860) (lf 12885450816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 963864884028997672) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069))) (node (node (lf 40134926082057) (lf 3211639) (lf 8560118002699601379364) (lf 40134926082057)) (node (lf 103915728511117) (lf 864770297587630096) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 123156845821996) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 7305577260705321746440) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361898505) (lf 123158389325848) (lf 1153035866164822072) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 954857684640038936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200348022960848916) (lf 9371909859828724056118) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2023669) (lf 1153052355618258952) (lf 2023669) (lf 2023669))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 100066027552796) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321749) (lf 1130512367651176462) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 828759098391986196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3457353) (lf 2097328) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 14362632278) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 1144013269854748712) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 17181925552) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 1062946280223637542) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 100065222246416) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027399305) (lf 7822284274044454305838) (lf 14027399305) (lf 14027399305)) (node (lf 202317522337872) (lf 107761266884616) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 936828446616682632) (lf 1008913529384468508) (lf 9076843033735778336848) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 963869282075574296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 123158724870216) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089211) (lf 8560027917512914272268) (lf 2089211) (lf 2089211))) (node (node (lf 10330428896601853558792) (lf 878301994572759086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 8265105201110486532124) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 138000521674774) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 107762206408726) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 114362497499206) (lf 13221568645)) (node (lf 57727112241161) (lf 1144037461594194016) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 1144024264971190312) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1130537660042870852) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 963877532305375248) (lf 1153049059096592422) (lf 774698310208405636)) (node (lf 8781505959783715618958) (lf 774704900767711256) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681671) (lf 7084369478396991160372) (lf 16040681671) (lf 16040681671)) (node (lf 7852564533) (lf 8560036922513145774088) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496403) (lf 900806791725080606) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104703966975552176150) (lf 14362001432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101255893) (lf 16845438984) (lf 15101255893) (lf 15101255893)) (node (lf 140204310388927) (lf 7231862345302922264590) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 846763051944411276) (lf 819754092724666420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 7822203200455068467230) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 13288824902) (lf 193520556802128) (lf 193520556802128)) (node (lf 3457321) (lf 6789149499130388987926) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 17181818990) (lf 4764917767)) (node (lf 11745452171) (lf 6641530507245635469328) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504384708614) (lf 7896017206044386557996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 140754334384208) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 107214463729688) (lf 1107999869354557520) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 1144001175226662936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206729) (lf 8265105214304626065460) (lf 15101206729) (lf 15101206729)) (node (lf 13798732086116386258998) (lf 7674728314962298044424) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 954862087049461892) (lf 95668450738216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 900805692213231644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955020955674) (lf 1130538755527983112) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 7674521155976508391444) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 864791188510081078) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 105563719991326) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 2097307) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1153035863883120662) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 130853024677926) (lf 1138821)) (node (lf 125906229436549) (lf 963875879145463872) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 900815587817930792) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 1130533259983028262) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 3342711) (lf 8560172045895129923620) (lf 110510650499207)) (node (lf 6936768500368374268044) (lf 1008885487810969616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13490512069) (lf 8265105209906579554348) (lf 13490512069) (lf 13490512069)) (node (lf 140203773485231) (lf 1153002877594271752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851336) (lf 711654507528044572) (lf 8560181070686570725444) (lf 1225023080250851336)) (node (lf 101716973740197) (lf 810743593928343576) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319301) (lf 116561118134336) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023657) (lf 6051207673089068548108) (lf 2023657) (lf 2023657))) (node (node (lf 118209782210711) (lf 11543273516) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 7896071240443822080028) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 1130493676355878932) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 7674728321559367811092) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3195219) (lf 127555697705016) (lf 1409359877)) (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 954863182198259752) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1130531062167699512) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 3506559) (lf 7674674288259443916838) (lf 24740957921293)) (node (lf 97318524510351) (lf 105562780467216) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8265042160611307880494) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 129751499767816) (lf 7986896979) (lf 7986896979))) (node (node (lf 936845489248239752) (lf 774708756708950046) (lf 1153051260938453072) (lf 936845489248239752)) (node (lf 9002857885867424645268) (lf 963870381587218456) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 139652204838996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994659388) (lf 6051207674188580175886) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1261038683667202056) (lf 11678277678) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056381) (lf 900806791724859422) (lf 2056381) (lf 2056381)) (node (lf 1827031) (lf 11007123492) (lf 1827031) (lf 1827031)) (node (lf 3473695) (lf 129752439291926) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 17181491270) (lf 11074183301)) (node (lf 57728185999369) (lf 79167521751056) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 17046683688) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1130517868967493702) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 1144003925214478352) (lf 1044936280431722552) (lf 1171471)) (node (lf 106114751783057) (lf 864776894657298456) (lf 106114751783057) (lf 106114751783057)) (node (lf 16040648847) (lf 105565196386356) (lf 16040648847) (lf 16040648847)) (node (lf 16443547829) (lf 882802293115224072) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091735) (lf 1008923970718318616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761481) (lf 1130494775062216712) (lf 1761481) (lf 1761481)) (node (lf 9445881521099197104318) (lf 9076536752677232869390) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8117414155484147122316) (lf 878307492533633076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 6715425577628246376478) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 15570526312) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 140749300744214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 792724804888477732) (lf 11208302727)) (node (lf 24741897609229) (lf 9371648630159615164432) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036103) (lf 8264961094718503436332) (lf 14430036103) (lf 14430036103)) (node (lf 893035) (lf 1130538761970434152) (lf 893035) (lf 893035))) (node (node (lf 10671497359) (lf 105557613084696) (lf 1099008063262589036) (lf 10671497359)) (node (lf 12282388627) (lf 105557411561496) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 7896071254737473241142) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 7674737322161552801800) (lf 16577880279) (lf 16577880279))) (node (node (lf 47830433718291) (lf 105564055535656) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251))) (node (node (lf 417827) (lf 954863187500105782) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 109961766567966) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1130504672546062372) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 91270471270436) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 13154779204) (lf 1138823)) (node (lf 1026919682161262724) (lf 13422362691) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702584) (lf 1144009971319816232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564517) (lf 1130538757541249062) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3375485) (lf 8707908128071660404772) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 7084333429808762830864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13490512009) (lf 8264952088618760306734) (lf 13490512009) (lf 13490512009)) (node (lf 17114718383) (lf 7305586267904576503816) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059469) (lf 878297595318222876) (lf 8707908145663846449220) (lf 114908697059469)) (node (lf 103916265447589) (lf 954858784151683096) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 7896161332227578953792) (lf 16443416773) (lf 16443416773)) (node (lf 2105589) (lf 101164465455116) (lf 2105589) (lf 2105589))) (node (node (lf 963870386419851410) (lf 1008900880973791267) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516157) (lf 7822320292945868685340) (lf 516157) (lf 516157)) (node (lf 14832803997) (lf 1130531059751780372) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 8560226080294565445652) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 135252279214136) (lf 2483134469)) (node (lf 1035923583015338118) (lf 17047249022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620096901296) (lf 12885426216) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 711647910458277904) (lf 7674728331454972461094) (lf 95117487743115)) (node (lf 131404458762415) (lf 117657408552976) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027415751) (lf 123156980039726) (lf 14027415751) (lf 14027415751)) (node (lf 16443662515) (lf 792723703497785352) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570224147) (lf 878300893987373086) (lf 9003074085033454960744) (lf 5570224147)) (node (lf 65424767508519) (lf 954868679756480536) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038151) (lf 8265105231896812109908) (lf 14967038151) (lf 14967038151)) (node (lf 1720444884563640414) (lf 90169483231246) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302683) (lf 963865988708352046) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 1008893184392364062) (lf 2056383) (lf 2056383)) (node (lf 1826975) (lf 1441947) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 17181098006) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3490145) (lf 134154378182736) (lf 1006706695)) (node (lf 1400875) (lf 819734300642705424) (lf 1400875) (lf 1400875)) (node (lf 1026930679425286276) (lf 1144037459110920232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226311) (lf 107212987154456) (lf 140749837828152) (lf 25839664226311)) (node (lf 97318457409680) (lf 1008892084880637976) (lf 97318457409680) (lf 97318457409680)) (node (lf 1071978771065159822) (lf 9371810779537410097204) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 69826975260759) (lf 140749300629512) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626131) (lf 963877533244899358) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 6715326497336932417564) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843401) (lf 1130511267736879112) (lf 1843401) (lf 1843401)) (node (lf 141304358772929) (lf 1044931880103510030) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10551960982613777399830) (lf 1008905279020367907) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499741) (lf 8264952079822667284510) (lf 499741) (lf 499741)) (node (lf 1153045214564942032) (lf 15973179502) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 8781478923887937257494) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 11068532857727317475340) (lf 7379409277394614468624) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 140754334629998) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222795) (lf 1335320) (lf 7305793459875714990136) (lf 11745222795)) (node (lf 31339638579237) (lf 123151745089560) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 7896107283534492270646) (lf 14430150867) (lf 14430150867)) (node (lf 17114783927) (lf 8560226073697495678984) (lf 17114783927) (lf 17114783927))) (node (node (lf 47830836371475) (lf 1335336) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 7822203199355556839452) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056415) (lf 1130517865075179532) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 1008906378532012067) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3293511) (lf 15839133804) (lf 1204363)) (node (lf 30239321546759) (lf 14228414548) (lf 30239321546759) (lf 30239321546759)) (node (lf 106115691389105) (lf 12080021544) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 138001998282822) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033287691) (lf 3473789) (lf 1153051257985663012) (lf 5033287691)) (node (lf 61026049810471) (lf 98965710602256) (lf 61026049810471) (lf 61026049810471)) (node (lf 15638012101) (lf 8264961095818015064110) (lf 15638012101) (lf 15638012101)) (node (lf 7449944145) (lf 90169080578056) (lf 7449944145) (lf 7449944145))) (node (node (lf 114908697043081) (lf 10940022812) (lf 1153035867104346182) (lf 114908697043081)) (node (lf 134702591025301) (lf 819754091852234776) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 9371909865326282195008) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248886969) (lf 6125057699778824273932) (lf 17248886969) (lf 17248886969))) (node (node (lf 13745439023113) (lf 1144008874291871788) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 123155772080156) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 140754333892628) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 90170020102166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 127556503011396) (lf 4630814725)) (node (lf 22542605918217) (lf 1008923970718318659) (lf 22542605918217) (lf 22542605918217)) (node (lf 680003) (lf 13422362664) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 1130517868833275972) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 9663963152) (lf 9002947947960004640806) (lf 95118293082253)) (node (lf 7010555477762724118670) (lf 9371900831738748370960) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 9371900848231422787630) (lf 16040730823) (lf 16040730823)) (node (lf 2007157) (lf 1153011673687425032) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 864780749256523806) (lf 1153055660864077932) (lf 12013723795)) (node (lf 65424633159703) (lf 13422362648) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 1130481580922486792) (lf 16577650839) (lf 16577650839)) (node (lf 14093884494345342271550) (lf 135249460641806) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10478164998020038606868) (lf 1008913530592428078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 13153894427) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 7305649325995941199894) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 17181769832) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 1008885487810838544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027736550504451858498) (lf 7895990184446622285868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257865) (lf 1130531063778312272) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961376916589078724614) (lf 95668450738200) (lf 140750643134532) (lf 9961376916589078724614)) (node (lf 1466419) (lf 864777994168942616) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 116560312827956) (lf 6510223433) (lf 6510223433)) (node (lf 69826975031351) (lf 8560117987306438590472) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136348821) (lf 1144001175226966046) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322663) (lf 8264852999531353325596) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 1130531058946473992) (lf 761883) (lf 761883)) (node (lf 3187075) (lf 8707908115977032499214) (lf 3187075) (lf 3187075))) (node (node (lf 855771350710796430) (lf 1144013272338382900) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 7896026205547059920926) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 16509747227) (lf 843843) (lf 843843)) (node (lf 3424565) (lf 8707745990788493377558) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3228021) (lf 1062946280089419812) (lf 1122313)) (node (lf 97318390292621) (lf 9371657637358869921808) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 8265042159511796252716) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906668716) (lf 8707502788712033533960) (lf 15906668716) (lf 15906668716))) (node (node (lf 6420178585566483398790) (lf 117653516083224) (lf 7674737348549831868472) (lf 6420178585566483398790)) (node (lf 31339638464533) (lf 819749693805658136) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 139650191573046) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 1153049057083326472) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 84023517546404981246148614) (lf 123158389325864) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542185) (lf 7379508363183486566428) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 140754333827084) (lf 2056395) (lf 2056395)) (node (lf 3178765) (lf 17181081620) (lf 3178765) (lf 3178765))) (node (node (lf 55528357437477) (lf 1144014369366499382) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575599) (lf 8265105202209998159902) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 96768163627035) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 130852890460196) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p30705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127c22c52a79002208492552a5856a4762951c40f0b72078a950c6ab0dd14a16436865c8fdf0cd418187ef25094a7e28c8162a53b0a1c13f83c0a53746a440c475f8ebe204294cc28b018d14e629c85350b054a5e32e921910d148ae221849124554a5621c806708f214a4949929502fd48b63148517245945a62209168a52b1e4c40e52938c7e14a42325291a4e60174436808d0ef721343bd528f80da025a1b6c65300e211ca1b5c36b07620db2946c04102264982906c1e924194a160f59284a51706640cb801101de024a3c2c8890f09180630085f523b54a26008800d03254a1e0068194a50b18dc032822a8f2721c43c9432f8dea1bdc0cb432b865e0ea419551a780fa469a941c5a90bad4a062f386e310be225444351af881a46ba93fc3cb07aa318a0cdc0410122005c0634197833600640cb451d8dee147293ed27d24fe3fec124902ea4ff09341278ff2a4fb3ab4752824b1d3d49ee0f8804b042149e61f685a123f949de1c1837506fe2caa33fc13902c119ee33f85eb0cf549d644f87d190f21f42939c6350cb91446288858283cb0eb41d385ad03c949c607a802890eb19cc43a526f82720652936c5e90bd61a6292cc57709a521be400886e8f9f49643e7526b8ebe21a2934c6350c6e42e2102c1e9006e09c410252678272059a932c0a101fd498e2d78582a4c302840635225874a489444b5259913622a28c1c1b72306160a0acc15924b147e61ff91f8a4bf15a42b684d08fff22c41d2880f0ffd49761a2925b91561fae44887eaa4b3165c0e551b1881646c20e6c1b50399495e3a2925587fe1a62062c0a1018921f644a887ca4a707d41318028a47f017491f5251866e08aa927c3ff0859205e3bb875f8ebe205c231524d80361812925c64308c710ec231488190e22202924c05102c5491e0f986510c0949160a0853509fd490e328806f046d482e035920a8f6f1edc44a8778a4834594434523f8876118c045923d902e224c3bb523b891211f46ac523984c20afa91bce3705fe367291ac06b09a548ce2829231913a20de4488836a45f1a5c07f84d2a45b1104250922b808e1162914c00b0f6a224c3ae5227874a200c912c8a70fed488e1f58414a44321442e0521f87961cb2226c4390899487621d845ea4371ed490cc893102d485e7f8901d0482401a90ac3371855484e0368092a42301f426946b58e521ad2907c4390c16120c22646b58d6a160a906c2ff0c1a00ec10347ef87161eee3dd88930fdd482e13080a501fd482609c8162819b16e4207874e8193032400780cca3fb47f42e052078e4e16c4380874ca40b06cc1f9817103ad480e20187270dda1d543a651d387d6474a900c3cb0b1216748ffc5c323fb10648fdc85710b2202a0f1c1b703c547de2d591f6a3f3098416582c4a3ef1c9c3ab91f588061d3a21bc5a5036605cc0ea84358a5e05a63b787ac82cb05940088168813710dc1d384348133026c0068098a3e701b404c476380a211523b0c00b0ec61d828f8c0a3018d47be2e191ed8e7a47ae8a9884ea3d30b2c8c7479b91221e6a8f3c40d0ea1479630f8452a3c7188433051e18c1a08128efc1f3046d47760f98657046d476e29e84728a3b10243a5450f8a1e14742c151d983e6192c11b51d785d20d9a8eac05102cd474e1e58418a3a3210c3f851cf827206623a8c7270ea11fce43887f2a39b07cc119445b8882116a8e5c44103e2014c01451c98c4a114a3b5d1c70cb915063b58882897b12dc25e85410b05471e421886aa38b18b40298456a387213440a4843912a1eda3d9c37315d51ea609d83c0814f06ec05342b185620ab41e046b790861ea218ac3150c561adc36947758f66170c3ba885aa36f46dc3d451c18d020b128dfc84f0b8508ee393823b0ca219543a851bd8caa08e28ddc1f3047546e609c8192a28f16548a351b7914e213a8dac15d02b200a28d9d19f0b8546c62db81b701fa07928d7c7270b6a1a5c3a751ad83e6195c11d51ab87ba10ca3c0c8890f0146760da919c8fcb1dd43f251a9912a204a8d3c65704714696427883d914e20f28d1c79f10a1468644d87cea33f22644284843914e225a420c85910851dbe3b78840a33b0f740e6519b87b646223a5c7270e954666409889510d5229645286a4a32f1f7c448889c858309841605195883a22828c9c0a90cda4622452c8a5114e21ca43bc0811d451dc63b88876a2f70f4c8bd5191a2a6225a8c7c3db085946361b783b90591462e0fa81f7078146261308294a30f20143cfc89b0f3d46168b88414a30705040f15181888a111c2c1517f89e614ba8bec67304f145ee2c891798ce61cc28bbc2e922eb09841ef83c0a2e706c42c881bea2e32264402516f85b60a528b6c1cd03920f840b3516b8b221cba8b4c62908b1459e3da916591261eea8b1c8b122c31054406c775101921763af885d0bcd1f5e43c87d68fa7229c3e9515f827200a28aec1b703c921d6352873110ea226644d8898a2b706cc1f6841903b245664019157914e1ea28aac8af0f6321643d85153914e22928a8c0a90529453e1ec842ca29b0f7c148514b8832452645288a71005451e1f181cc8f4b0fac3b9c3c903621064057880b038210763b987a4839706d40e5441b883a0e5c20d51458362162c1e481be8b8f06cc2d083ed03ad17162e3855b0b89450e1bd83e90835) (ReplayFast.packedGroup 6 0x1c404b53438a521c3c801534187ba072a99fc40103bd4cee7f98fef066a4cea99ec40703bd4cee7f98ffb1fde091431b806125be1f0c40f924b1fed4ce61758142a66f01bc04a52b5a56a3fe28bec61f08ad41ee8be907aa63b4c749075335848a3fba4a2c0df128a4cc2999cff708ee3fd2998c7850ec93f067e084831f794cbe01c8635241e4a6c232475f8072483c31a875e8c270ad4309532d8b5a07827b5c06103d63dac7898f9f026600d404e8760a65745b409551698a4245a2994c07110f14c9e2dc81e6a64b187c42584d4a31b10148c653238b6e0782990c61b0cc14c7e7a484771e8d4c763ae8810a6373cdc0828f12a11f4a3c008806d11251efe3df822ca11b423c84a848321194c6679384831e454c5e8ab81d6a62b193c23953139e9611f47a453119e96120c7a35073a0ea120c839508f88fa11dc84751e1a3c2492a983c62508ad4c0e34f8ffea5df15cc2bd84d2a56b3fec23e8ff6a54b02d401452938b5a4572948c59507c20732945c5950391478641087c5045145f683e824520dd45b626a88a7856a226e32891de912b16dc207915c912706540cc8407112316dc8ae488b8e2a026a444c65708e521e6324847290e3162c2e0423380f208ca433c07325152196240929090c706d48b648618c6e4bba11dc1f3047521661ea917c90af0104983484d80d64c0a425c6450cc1212619b92a4908f10ec949480f83d247820dfc1b1037d074e0d981d283b306cc0ec420383d2080a104c1e90411081e0f48206838306c40e04451887211420edc1b303b5075e0d981d683ab06cc0ea422d83d608b2232c43b08c908a60f58228844f07ac11344678876119a3d3c80f0f4d1e3e407878e8ffb21643fe483990b2215a400c85910711db6400876c8feb20043fa47db909a1f6a3b4c84d0ed1207e426881e8f2b21343ca482790f2209a3e3c8790f8d1e3643c878c904b224441247df91221f7a3fdc89b0ff51f2644d87c89057229c41547e7914e1f9a3fcc8710ff10b9e43882e6908b21c444544b1911212c23b3c8890ecd13d644a84f48ebb224c3ae45e790ce179a418c8650bcd20be43185e6905b21842f345679092159a415c8450acd1ff642585668ff7211c2b344f5905e13d23fcc83109e912c641584b08fb720b425843a58ff60e923e5c7fd07491f263fc83a485cf1f6c173425f8f96097a3b3c7c904bd002e3b3800a8ecb1d94005475d8eba002a3b4c76900151db63b6800aa55b06d495652a980c64ad2300c07b0c01490e03492a886db110c1b6461383e6490a102c613040949162239244a49701a4925520d849648323b1c4410ec547a61ff91e8a3eb1c9c8fa51c9888247228f2c44123c94c3e32591e2a28f06d48a341438372050a35ec7290d7909ae0fa826a8e931c9c3a4474d8e4e1d323a7c7270e9d08d60f98234838f06d40e341c9836a07220e7c1b5039d08660f88218842f07c410b421383e2084a10ac1f104291156220845488e7110c23942f383ee0bca27fc44709fd08460f8821083c306dc0f041e7836e079a0efc1b703bd45ae1eb916a88af110422b44538882114a8dec07923794b562da92d48a87194c2a152b980ea4ae2903c409240d033639380cca35b01f48d651c588824712986c06300d23d0a985c3b907660d9a119c1f30466063c07f4237805217dc11b445f8c6a10ec94b845ea61304648f95307823a024214cc0e5005108ae31b81eb25da08aa149c29307560a62982c56d09ad4c0e08c8090a603046404c52ff892e110c29d836ca5fb15a42b684d2a2ef10148bb52fb808e025a3e2c8010f894afe12292bea5f3010c97852f786960f0297ac04709424a3a979c5b123cd49ae31a926a8fdf09143f752f180de025a977c24524a24bb6920865ca37b07cc1b191bca5d71c2c04d529586724a52974c57b0a894b9e19c852919ed4b960f983530caa08d211cc1f3047208dc1a582b08dd707cc37552e390a220d644d88348a3f461c20945118a3e1442970c1eb054208a2227c439089d4b7e0f5822aa57f07ac31b92be902f18d440b52dd8206022a96dc63508c5469e0f98351234d4b6605185828dd7195437552d7a33249ca437c6650ce91df6437877ca5ab1a5c8f352b38f8a179c4008866a3b701ec8ed450d8a1a160a266c4cd0b05150e221807b0a8611ca952c24300b64aca8f7c3ef10bf167c8f7479786624b2a004c6390cc61ba4443888f112a200442f87970bce00240bf44d9a54a135626a857509b14b4e30a85030d95127e30f849ea5a316ac2eb449f8a32127a3fbc8a70fee0e92967c8010f2d118621d8460a59b010c04952a780d24a9c95452cb83e6469a959c64124a21aac37492b30f894b2637d836aa58f010c04852a7a54e1f12962c043012d11662208458a5870a84960c46301c21e1440d52ad8b2e0722409c813112a01a4956479191261e4295fc33504554af6220804d08ad0c6618c8311078149460f59250a57704cc0bf51db8c92110c24a91daa5730acc8ec52b78bee17e401452b58c76118a1afc5b50ea10d661ac835f07814ace400888ea563225442f85e6902b07cc11c45418a822052957c6e910f622164498884a55b206492552ab83d6016c928c64124a11bae1a98238893f110424f46e78f3e1eaa134c2690781177637585dd0dcd127e028849ea55307ac321822a893f)) (q (ReplayFast.packedGroup 6 0x4d3e3cc81a690832104457534d817e07323ccc79f0f314d2e1328674a69317ec33a514f87fa0e348a75347809e08429a1c16b0daa0da299dc62104254cd62ca919ca667084c10885e9001a477a998c59503994ca620292f70591457e310804504293c8e24c932887174264180838a9e1701cc8af413b82760bca3bcc0751e151dde30680310ef21ddc4219165101e081c79183cd04b218dc02d8f2325be0b841f882a90fae1f2a997c5ab0e994cae32291e281c3140c070489b80ea226a992c6370cb94c7e3fb87cd04f14c760258214a6371fdc44b872ca63318ac109531388460f0294bc62d252d474602791d0a62316cc8ae530d801a085a981c62d00a63ef296ec04f0c560c8c10b52d7907e14aa95fc04d08a9219601781a510c94ad6316805308b519ae335826aa553160c09e84fea54f00b402b92dca54314f42478888a5370c7410b529780a61162942c4b70a6f14dc2988582a4c71dec942523d85423c8a907c5190ec545a60289168899b132426651d18c42426e18d8216a1330c0430b8206a12b186422650938c7600b4084923ea11f0ba41b4438ba3a20e2a846c281047217a410b8215061e09f415883c1069a4732140c281062e08423bfc27d0781022602b92a9247a02223aec75d0efe02ca842c30303422c7a7e1c03f08f23f0c1034f439e8621aa800c2e9080a0da27ffc5e904293fde1ef91889feb188410a4fc3908621ac9394fbf89ee498a7dec81523be085c8bb82149f0718b410b4f8187660a527b5c7810ec93d4625486609e9f18b410a4f4d850608527a5c06d01213d2602282109e8f011c04a4f4580de02427a1c843040d3cbe2db81e29e57183432e4f27903e21b4792c63710393c8e31b824704513c7e30592d703053c4e2b484d09e170af432891ba853304e414c926e91370af444d4515880e0da2286c5150a193c261fe842e97b717043fd8850955304e48ea4a5d85d20c9240dc65523bd1efe454873c8ec315e42c084d281bf4a6c95440059ff2037c002806f09563fec3b08ff08f27186c43745218a42116a3c2c5f30ce91d8645393028ebf1004219444f8802224206fcff101be12ac00240e385360b5a06fc0051ff23c7c06f8f431e963d243df930d09423d1c23a80e3023a2f6c784413188120f02071c60b1026060c78480e310d2459490c846510ae01b479792bf0a523d143898f4e81c71a849398f4d048a0a2c7a88f831e89037e78f80051ff212847f784751fee113c06f810126363fec3508ffd05163c4c16e40df88ea1efc21d924b1032208440d878501be3fec23a924b10361e1403087bf0d4204c408e875f01c60a6c0cd82db051610ac84f475f823a11d492588210f8a01843af8f9f02e605c4554822d07223daa3afca5d0e263e7c29490028263492c40c91a91fea060c3af40df8f8a01840f5806d10ae4c6c793813101be02743afc7211e5504c68d4806103d607440ca819724de04c4198822d01b61d843af8f23007a3c2a3afc183006a3e02227c44f1ff6492c41087c50f7e3fcc0308f25257e3ef2227d24b10361e14410843b00c207ac036885726361d7c7938245089e1e4a7dcc42b05b53e0e21582dc9e4b182c122865d10d621a48d48f25030601b442b87929e4f01b442b8f27013a037c0e8819524de04c47c180350ed93dae14d82da9e6f1e7c8a24f2987560732792c06122ca486495f924b1f7d3c8603292be9e3f125c0024f1388564012787c28b0cf52fc62dd875a97b7204c0c14b43a432492a4a2c63508c6182c94b48f38b72457240ec60b0cb91e4e7928f1f1e46492c305921910d249ca227c061013a041492592a710360cc43c2819703a2037a002c00500de026404b8041089d1d7e8438f210ebe4212227c88926550db6304865c830700e490740059e6e00147f840e18c2a113a002cfef211e0db400293291fee018c04c811d0202190c9258819103620848d487850f8a03840c184d52646191442585eb0f060cc4116829b0d3216d437b84090e9a1c7c1b5478389b22fc40b88cf689b305d40b98bda83074d0c5a140e19e1e027407082a11f86212c303861f1f7a05be01c844c800b3cdc847836d000a3ee490b84d8800b3fbc847836d02de0264080878309b204747fb88f300be492c40d881d0f0a1e4c846894501be038c002809d043a060c29487131e5125161b68ff92496207442288190f7e10ec02f908f1ff605c40b98f131ed64cbc0218ff522d24004802870d2542400a479cb430a524cec38990028f07423c7cf416f86da423c7fc8071262a026404b81010056011c020804302dd136626c933d212505be9918f9f00be1e0c4798bf1128e05bc4a2809d1e2523ce02f8ffb1fde05b40b98f131fea07ac50d809d26391e0e02f88f31fde3c4c7ff8f6b013a0a843c180e0a1272bc46218173175d42367fd93351fe513665788c4302ea30aa1b6c36d1ff213649949325263d1366989934726210db61b6806f1112423403780970082026426c812aa11b0db403788891ff24bec8465091a6620382839c04722f90db6839836d1ff24c94999507386da4ad27e0c5750bad1efe31b864321290db68478ff900e20db443c931508e618bc7e0805f012e02640238041020241cc98c809d21220a8484980e1067e1e143df5093a136120c8495091a132120c8484fc1a5f63f029a3c047268b) (ReplayFast.packedGroup 6 0x382c24ad42d092a134a6a4cdeb1a92353411e8d528dd70c743b08ddb0e461baa6edc2850cf51bae2c085790dd650cca1d85790b0248443754d6f80a24a7a375cdf32892357218ed44f09d2380ca28944f024237b431393bd050a013c18e87230e32508218ec21305ea06ec0dc91cb1ade37046e78d8b048e093c2438db31b761bac18e8de11bb61aac07085418a824b4a6f6cded28a1380ea28800d277a380a6f6d4390e4637b2a28c7611a89513e3b08d451c06189c9de8285009e084c16e8393075a0eec1948719289b36ec1278dcea88f511ca264e03a8721c8c2528deda85a37ae6f68249048637aa6f6ce03047e37b2a1ccdaf049a373a716ce2d049a37b2705c24f287137cea278e0b047e37caa27c247049a37aaa26ce2d048e380aa24cd4d04823522a23c24f0486382aa22c24b049e3522a1ccd5d049237caa16c64b26414b0615984da851b189c14682148ec350b43b0864b09564c823b0cdb30ec236ec11e92c0a85b1d846dd8dcf04964b066d78d6d1b6d1d866db8d6d0ec206e40db8da100da064c1a88daf0e4651226b6c04527791d863b0802b008e011402080431b6e4b042f585f30cf609b46b68daf1b821864a158dcb285a08243dc91c3212a060c23a86611b9d50b66c583050e36376a960d2c10cf550ae0919444a5831d840068db7008a50aca1692c108564d6c8ef80991b5e12aca2452c1813211d400680411b6e0b6c14d8d6d092e12ac2538dc71b9e50e46e580670c6a360c08292c0a85736dc16882cd285650b62f48674a8571d840218045001a05ac1d683bb23be19d4311832d28591d863b09447285619d2a25c163065950ae0dc81bb2855511e0dc81bb0bfa17fc014476180e236dc42694470ec151266d982411b9d511ea2281231b6d51162538098a77b0a149de529b8c564a6aa21c7230651510642584da8f6f1edc906543f8c525062a1ec47b08c550ee45384d6a87316042bc81bb036e03fc15c84d0a8670acc03a88a7286550de11f808aa86b169c0ec54338b0215e48ee84d0a86316441eb8730a85f456420b52c3813a18ec03192c2a3bb01f48ee529f837206d494f542d876a0eec1ca871306dd424e23f9092a85717bc2f88028893b1894023849d08ad5016a028dc0a463110c2684d7382a248c26b7c1b9037635bc8e58d72a8530a3c33d54278c361e143304d73805a00cc6b954259b8211ec6e3542389d203faa10c3ad07764cec9ff804f0651507e1c783289adf00c40168d6ea7b3013c9ec52c1813a4b02a0ec28f2837189c33a54198936145c229541780ba1192a0ac1b9036a013c0b154138cca491aa08c1b9036e14f40ca540f8c661972a06c6250936115a95bc1b903764adaa05c6450c921342a04c5f30cf9501e17f8337183150166e384791b9d500e2d093eca57714941988059033e4aeaa00c53b06d108de0f98236a7ff06e40dd821503e217bc01453fd87da105a981c65700fa4c0a18ec31d04254fee2c4938aa7f3162c9b353f7830e063401453d986464f629fac4070b66063c0f153f3880e062c0ef53f18b16444a9f7c58b2226468c2e0410d8b8a04343c7885aa7db076413dd1b70b8109de13d839904ed4fae8a9915707f64f040ec8681019e136a974c5af25d2136a889c3d3015e07025f6c59f0b422fb277bd1131dee11ec88c53e98152033c09552318b1a1b24399923127c94f9e2998582a7cb13cc28453e38d0e43b29f0c6f708124f7e2da874ca7bb1c2c1b553db9d7a425c1239076a7b318ac10c53d7881a0b1e37a85b10e990b0e16383b305854f5637a92d4a7a702a409353d191561cea8a4d1490e754f3e3e982a2a79b195411a53cb8152071a9e4c3ff05ad4f1e03a91cca78b096410e82a4a7434e8444e53c38d0e4f061fd85a70e794efe1ff82cf08594ef63138214a777164433987e30e614df60a2937ca63f096498f53b9827a1ae635c84fea76f0f6421852d18eae4b428e0c0cf23814ed63fb87cd04e94ece2ca9378a7630e4c21853af8b6a47d29d6c07923994eae84190f12753189c10953a78dee1d323ecc7b10fb1465e1ee936a8613465c18453a58eaa46ba400c3dd08611f8e12c8897113e1f4c3e88771054a09d412086a28acb1f4c154430b86161f743f187f710021594284427984b209e29d1c2e10d924d929cbc5950ea616ac9cb53a1906e1422073c4b301cd4e7e3b48830a73b0fbc39d539b84c203c415f539987a21b243974841908214ba9cbc4eb0bad4e4605e9390a72b098416680f10d2e103416253938d0e1cf29c8c0b70051039e07380a6a71f0ba4194538d8daa05ac1b5538b882a4e268b88730a6cb0f449b2872ea70f1fac3d65385846a46b434984d4a707194411a483b87c64e0a27cc4f902851f9611f90a4861b20ec3f2830ca70716549a653818c4e085a9bfc3d70b2219b439846a78ee21a9a9adc3db05964d6a9bec6bf06514dee10e8342a6f313ac9415377828a0caa452c68711494d262f69348a6eb1f5c3f65373907216f29b8c0f123f14dbe201875508652296452873ca6db19cc8bd927504e91f2e170821d0f961f5c152536b87fa0e44218535388164d4a9b4d15503b14d9e0a681bea6cb465c185536387660a429b0c4030eae10ca9afc15f03954d76167935b87fe10ca9acc59526814d5e36f873aa6ab0b843fb535381da4a4a9a8c64b0469))) (q (q (ReplayFast.packedGroup 6 0x23caa66c0d929995536080948aaa9737a48c55549982a03645db5547978252045af5545a9022e22aa1c46909a95506a30953fa2aa075a9a1d4612686075aa9ec1f729a147069e091c1286954e66dc9538aa771a5c9798bf719fa520c69851bd8d2e46f2a9ccdb722ed45be44c879f07be16449be94110e620ee48b755378e5609941e0553587be08343678326a99b06cc8ab87d3299a1fdaa59c5a729655126a2482a4aa67324c8898ba8aa6301ac04a552f98c252045bc552d8ce6096413a5521aa422de28b7c0a90cda45baa95cb5f01b22de2a94c7ab2a4f1e7c8b95525aa0245caa91c20d0d9e0caaa88d5072a4254448898c8eaa0f2f048898b5ea4e3541c63740f981f249c2a90cb5f2a222e9aa8fc5910e6154763798d12aa370fdc0ec55198b1a545e44c8730aa2b06e41759174aa2716441eb950b037d529e16d94a69eab3d549e390a0aa1b0df4a86551181b20fdca485385a78e4e12a87cf3b278e4022a86c21d2011542e8ca916aaa131f443d15507a2262e22a82c15702b600a2a81d15903a554068c38418a9ff456420c54fd900a106aa7dd15903b153e61dc83a9039a52fc00b80a1102a0b22a7ac17b1f4953ae1f583ed1795539e9fb81e28e830f7c1dc8313051d1bcea7394c91a6a1d0416d94f50dee1bcc11a94ea91e708ec03a88f2a9eb53e416d94f4a9f310241af54f78436475a3a0cd3519c65324a738741291553ce1e59179114620348e98cb6a2f3321c8bc8d2c8e831d143a094f305b64e0ca75ccfd196e53ac62654f5a9da4052a79c2e906d20d9ca78c65129df01e48ef54ed96920dec67e54eb843a0de485054e9a0ce417c34d9062a9cf34d4a72d1af0e164b52a71cb4f02f62b92a70c3b907560c9a8c1c1e323060662a6fcb311a0a05cc5f046bd8b1a1cc2176c2ed0d7953765b68ad7070a40522a0c54101c1536e1938329009e0852a6cc673190d535e35f86d10e5e45aca6ac58d1749534e2c88b9ea37b1034a4e826101fa41cc8de82c8a5e71bd497954d185d600a2a67c6cf0e495336151833b03a549361ea8591249a444aa65c3cb298a105c401880522ae2264398855b0b22531c5c454978d7e0cb237fc6ff292d5326a468d34a97f072ca5f81cca98f2b5c9028b5ea98b0fb41f48be0a987012c7fa54b787d652daa60c075102952fe02480c6a97b07340e5804924c152ee79c8c3d195633c49e394b9843a401aa5bc3e9193d52d60848f14a96703640ec54b1a8ee0cb2a57c3c1231609943025231888a48c2a56d42f240952ae1ef830f0efd52a600f8198a94f087485654a59d46401ca51c06f23995236390948ca9430b64813549f85ba409aa4ec5b9081e1d42a4dc673203d45e62c6917882bf057c0e7549986360a4aa4bc6fd0c09519e2cb9466a92b19cc16e901ea9271bdc96a54918b4a0762a47d2d50e1a46baa46d1af29170b6c813548981b205c40e95487a9022ea2a42c40707813d360258f4ca6bf0f849af548382f616940eb51138b22444aa40d17b0b224654889547f86f640e2a3ec385083551ee302947104620d9aa3cc67320c551de1dc8296a8eb45dc16d46c18d824ac2a39c293052e098416d54718de21be4302451585d21452a37c3e1039551b62d784d6914b0fe4452536d87ae4db29fdc3cb27f53f0e30c8fc29e3f11f478f494588f22512a0fc6d1283d51ae3148452a7270fe49c9540f8c12503a103c617040d50f602e943c9ae70f446b95367879e4d9a91ec05b24794a6602692988ff310fc3fc44f5887e13d2173c1ef05cd097e0f6825e8ecf07b43b344b1887a12c23edc43d0fb51fbe0d087eea8c3169ca30535787ea4d5aa08c3d728214c9e2da9326a12b00fc84a53998b1a4e62070c03d01c151a6036926ea69b0f8c9a6535f8b2e4d7a950c07b2541211e0338846a8ab100494950738b6e5152290c6290a413d3e0298f4e8947128c839488980fa2222a33c1cb039a02848da546582ba073aa0fc2e902be507aa31c80d23a551861fd873aa6fb0f5c2c8879f113206fc9be916aa8bf16340a783d7037d4d5e2d19356a8bb16ac204874ca8b70f1c20954598b1e444aa2bc5a722ae454c0eb83390e75515620580fd03cd514e2cf85c0a8a305c42e3544f8dee0da2438c59d10e14cf60c7933c886b10d40eb5449a2a61cf439c8563067a1fdaa23c379083551162d2817303ad50ee2d085c310be213c340915723f2033c0ec54398b6e50ce077915ca85b17048f5873aa84316e4207874ca83347ec2e154118b220702993c6930de61d2294fc1c1249b1e9c4518730a4371bd43a452118806342a8f0c68d0c09472e207932686930ccc151434786920e741a3452180a214828d9c06d239d081e1828206a33f1894a0c4e2d80f65042705c4750cc1380e0b88da09bdb01a46f64df3803a49326f6c64323c137ae3da879102fd118e90d84629bb7182c2264d5d891a4c1a6a9d1b30e6135368cf8730863b0c746db46eb88ea47122c0c38f032d0a36025828c863b0c746e94495849a36ba18ec761075a0eec18e86eb092a189c9de8285009e084c19487191a9250cc2c04d49a88e35746a682451aa516062c0831d092a4ef4006857928751256375831d0ec216042bc8d492866376c6a99445092a35726edc31d0ec21bac6a494330b0215e46ed84951c59376e18e87610dd63524a1985810af2) (ReplayFast.packedGroup 6 0x4e0c9e693c7239a528c325807904414f2e10f840107fa4f2c17554dd843a404aa5dc4f30869523e34b82c8a2830fec2d3953f27813bbe080951c843f095410f8d129c7711e4777421f8726087a4bfc3fb12fd087e8f4821e90ef0ba41b2421f84aa087c71d839310ee38ec8a0838f2a75482e3cd81ac90ef32ac61e8beb01b20f7c0808db9297636dc79c82e907822cec9058876a28309548a08cab1c76087ca47838f297233c2a47c255228230f2a26c3d729b94ade2db917583c601cc8ae5141872638ea7b0c3df02b603040e34f5b81223d5402181c69eb3401c79c82a120413d5602080909e6303e40ef4f2d8ad215b426d4e7d843608d49e691cd278e192c03c8e7d182a327c58d8bcb01020df40b88e929cfb3cc473e80d917c23cb45724e1b9aa2386c1278e229e6330ccaa48f311eaa0ce47ac4f5784963f0a73ece7d1eaa093c7ab4f35aad201b40c94f2d81020df47664ecb88d216bc2684e81843a0df48504e3b84aa087c74083df085a32ac0808c3d202a3b2c1748e3b06d219548ef807527e63ce406c8bea9c77405476582e900f2477c325901d049e38ea765c21b046a5294325824f20393a061ef842d19560f7c2168101187a52e480a900719e2090c17483651c77523c7514d49a2ea3b2a10fc21f07263cd21afce3b1ce2093c6b4421f9e6a087c1af8c4d07be10c417483df2a6a35241b486550de21c248ef806f1be654dc73dd44d1a89352617483df020201e48ec88a723be560493e820b04fa0a1495b83c11baa374434d8dd894973d146a3422184424ba4ac542218442292c06c8c0325d21a1c5ff86df22810d7e10f821b27064f349e391cd00f23524796835f294608d432591cd00f24f1c9e69383043639ec58d8c9f01020df47524e7b949639ec06c8c0315ca1a1c1be90329cf739ec740950e9e5b5524619950f1e5a3a0619c8f3e9a9354ec10f42219d023d841278f5a843f3cd410f958f2b2a0f7c21882e906ce1bec1b283df0e121c14110832928d23522acad58f043e30545db89bf2afe315aac9c06b0122003c07f558f9e6a0f7c9938f35043e563c9e5d3cb2b23292c64f53cb82024f2c58d8bcb010256361be81711f4a559c75253cbab1a0fc4804837d15ca4f2c5a9558f87be0bac993c755086147862da932723c21d3aac6c21d1495562e64f8cc1198a2f2cac4c5a507f64d5c0bd953e94972f8468489bf87ee4f2a42bc8570492090c7f748579d4208f474f446388c609141218eac88c740341278ea085d730546198bb718ae0fc49e5421f9e6a06dc10f83df086208861ef82e92a6e0d9cabf95350df21c1434c832703e209f4a3883c1149626fc3438dd8843f09b417a810110ae2c6c60a8c9f01020df4752900901323cbc110821f08ea523c03682eb012255e4015820b008e3fcc81484690c320824231902aa69f0f5c9a7917290af3cd41ef885708623134ac48b3101023a8475282450e3a3ab2ac4c21d1d424024127871d2019561e18983c090af3cd41ef810110ae10c4797806d0122082c021832b19fa08748048fef04961c54806485787be040457b8f2f00da024442b820b0086071c1958b6d07ae1b44a6b8c5111421074a2f4f3582020b6a73dce7b1e66093c79a548f87be01b4a478090ab0b42d4765824920f1560e1258feeab030f7c7a2948f8416523aabfc2e92afb1bdc1b3557b8d021d3aabcc06d033155de3f58346aaeb100c218557380f2229a4bfc261057e0b04067868112fe50d23a5d383279a1d2aab8c011033155ae0378814aa7747349e3807903bd45568aa9392a7971a1ca59897fa2aa4f0212ac41104a925f69e5811092071bdca104255aad60fbc1e5825506e2105c403879b1006455ca9d838f169225f44818081189925f667e868917ed240e1b8907302d606b212ad53b04aa06d4ab894ed12fe45bc481838512f955c6ab587350eb640e2ab7ccb7043a33f2ab6c5a3272554eea9d956b82020bd43795567a5123d2a4bfc907070a25faab0c6fb2aa3063c1b4554d82e20d12a65c16b03c5057e2cb815ea8eb4e0ca3a46898b4e481212ec25d0d120a92a63c07925d151d68d693c709a945d675f82411dfd45be174953522ee1ca4aa8506b87d20dec20b4255820245bc39a875b1bce37a4813947522de1cd43ad8de72a9a409ca76903907de559c40487c7100a22643cf880322ae04041e594d720d62d2462680811d6645d4a65825517122d7c2d394c684ab19b48138081207209846f483df282202a414b81f92956095415b865929d145d604c84751bd209b417a840b22ea52ac18890051efe185c01d82090f72470c0709045008e3d2c42681deaa9b45bca9dc7350eb65532a6ed17322d6525e0a29496a91f010c19251e7aad206628b7cd3522de523c69a916f0e4e1034a6e82e922ee54e42bc86f723ce0ad41b354dda2de46c4a6295671006455ca62953aa2df45bc08082db0e42409a8b7c1012ac253ac16d94dd079245baab4c2eb02720c92ab3c41b08320f24ab2cad706f62e22ab1c2eb064d558608082db1a6a53742dc840f22ba558417486f7293a226c1b35561879252dc8b7c41922de2012aafc3cb0e5d557604c8eb2aab71c043a85559978252cc6305459978251645fd555787920f1c5b855558dce52caaa9c21d04a155461749177080a1caca3d554f83f20c9a479c40f0b72)) (q (ReplayFast.packedGroup 6 0x45aaa79c2b50a39535e0408b48a6ef1afc9bb54c98c4218741955487a90e324a9b4c17502e22ffa311c6230ced4c760ad820f065549d68b1873c8e5b49d43964ec78b621d42761d38706813a869e083fb0b4e4da274fc6270ced1e1e36f873e8d9f0ba436786cd28f509a639582688d2b0f5417486bf29ae1e1c44b934317511a4634886950c09249e0c58185005121cea9f82c48fb33ab475082411d3d034e43989270e6a034c08094c88443088458d466b8fb2321a052c0a50cd5249e4398101043e249a515cb0b01023022456cb31010230ca439c39301a51f660578b9e82bf0f1c20c40d382be087c069935f29e6344a3e6c7ad0e671e6c0d5415f82be1d54761415f81a63b0c0af875b08020f84439842c8d7b101cab04349945628bc01442798b461b7c9ab84f302ea21020ffd4f7263a0c920afcec301a60f8410f875b0fb21af412e83d502be0ba41fe941f03fe300c69c86730b1a1cc444b889f22ae1f44399952d0d7e553a0ffc15f07aa096412e81ff17f619cc343858d1d8e225c398415f81a6564412c825d07c20f541a48c032a0e19cc3e6889704f21cc4054858d02be34e21a4c3d504b219cc34387890692225c15487310fae156c43bc8ad27251af610f87d91d861d6c06983e1179633141ea867310ee0ba41fe941f268632f444b86bc90ef087c3ec867307aa562ca8788770f55543e5e58cc516361a2464f41ff81b207fa9a1c5a707f6455c8a99342a74f10249d354f7864a18ac19454bb8cf6407aa50c6d50a8952162038366a8b30f840ad832b0096071aa24c37d18794f3e17494849d87087c761810129414e7e19383c103f2095c13a50d38b4a52ea763c25d22a61f4c3c48739054a564436a94f690ef2264398858d0a9232f2399c3d501b209640ec81d30ab605ac33988770e66086c9e788969d87026c439c101043e0b5a3ecc7d918c11e96193862729b5069e3d6879b034d1e8e86690d30d3e433a069c0d3173d0d2633987cd10e60d223c4c3f90fa65122069c59101a654443d28ec2844b0fbc20c40d3843e034c3c44223844a088c9cf427380e6064a069d51107b2034c10f8ec705d20c9c19481f9028a0ff41eb945922e61e743d191530fa254aca8780af04b209caa87d50f192554ae3aa8902aa1f0fe4343956d0e7254ac6474ec7aa223b1c10f951107b251642008c6f1616040416b953b1d023022a2cd50f28b154ae36a9550aa23087ca97550f88064c9aa6ac5b303cd1e266558ec718ed034e3c480d3043e2e44aab8b7907d62e4420c88051132535aa44d17108313b0e10f8c86924f0b6473e478981a61afc10f878718ee31841e483eb083215968b8916a85470ba4aa8422181023052069c0d304420a8c49381b707b21004393918b0ac91a96200915c8acb1b3c2b2468b89c604422b2c6cd0eaa4782110ccb70d7e087c1518b71175208841ea825907f219cc3968897113e1f4c3e8877105520d2642c81050d490a8e15186bf0f0d0a8e35f821f161645ac450841d2a65042e8ee84d481a71afc10f8cb701a6100caa380d907ee042c12c83d529aa3b0c33987010b621cb43a888970d0215920fec16b043621da085c3f701b2087c5858b7122d6225c4509157083a52240e9951118de05ac380908e81a732dc12e954504b21afc069878716be54ac3c4868b1711034e1fe810b0da2034a085c21f196e0ff4acb83b104ba551412c83d915ae2ea45af952b07aa06cc0b883491f4a3cec367928900e646e410a832481a732dc12e9545015e0f4c0d8821f2b2e09640fe82a3043a034c085950f01022b941a48b52aa8b087c5858b71192655643d5879f2a67517c3688c8caa430fc41fc8d08aa170fdc8ab87d303b20aa42cd957aaa0f455ca6694b31a1153561ea83f704b21afc7638b89299a19cc44b87330da25352a2cc7d92a8e3b1c4df8ba89d8f096405791130f461f4442c4ec387aa1e1ca9086730f5622643964eb58ce61cb23eccc93137e2f023c4c25d17522d7c0ffc2552966086c0ff4787aa16444a345c3d504b2533444b94d6869352cc3d587af0f921f5c1a442e5aa8a31ba171c24b21490a8e12e8c0916da315c5db9555222509761fb83f9180507fe3ec82a283d33b0c75a824b1d8d034e10f952b2a9206c465b95952b2e036406b80d303d107f63c4879f0f0e455ca8394b32a6507a60f4821d1782256c601945907ae09640fe81ff0f3a1fdc3e982e305ca0974152876d0d16179aacdc0af2b331e8c3e88276ab2f49c46848be10f3a0fe48ab94b2ab2b54ac06c950717820f5c3d180af04b21f44139446388c63a948048247205d563e2dc9180aacf13bc82d44358b4a10d23ccc799035d41f62c79566818b499400680c49d6f4b2c26d47e59d6e41f43f28ed49d6f3adc123824d20dd56069c190acaad3163c1e49567829e06faaa0c241201154fe34a8815057d3ade75b82411d81547600a802702c54f2e2008430a417194434c42558b4e0fec174836710ee1b540b5954084431a1c5bc421f843e08841ff8255080a33c42058beb081a040461e8b3b010205c43ad8eb32ace3eda777c0b9014d39f63ad90268ddf482c3d64221843e088420182f50e6a3bba27dc0f926450bb61eb9172844309546898393043e0ff49e582210802528c73e42eb89f61bbc36682ec8443087c20083fd08460bac9e591ad046a) (q (ReplayFast.packedGroup 6 0xd546ff92712972325a6ffcc4d24e20b8492d83f1043a4dec6ff87e90f3e5534a1a8b70a4b731345bc846b18c105f61fa86df02fa496c9bd54fd836206cc5af54e7a1ea0874ac054d7a2c64d5a9bac1e322ba05ac067834126ea0a9aa65c5b7299549760bd925ca64f16cca7348ad82e25442235c1fb08d508861108d348f0f46c416b446b8ce64c9a110c22101a6338a110c2212b3a034c080878707c6409c16d829b29ae3acc04c8f5b08ea0154235806f209e404c6f68643249622b441090390f8a0e54198822ca9af535c62654658b2e0f8c06094648f0f088462688ad173e1e1c3cf94fd1a2522b61bf838316750886ace935b189a56741ed88ad26d6088465b95911d660874a519012915b56741ed840108620e4462682212ade3aca110c221115a1a1c10e90672706404aab7d4a32ade404aad4c4011e5d52ce1fc94b2a69f10149a753c985fa1f2298dd3c90861422e88593a9211509be1e6826f06020bdc98d41a787ea169c0b881a68fc31f8412b87d104e9069e0d381d6aaab0ff4aaa55a78d0e09643e55073831e41ca959c1eb2566089aad2c3cb0e614f960a893e4ab470fcc1fd8d08aa9b09641e687c88ebf0f743af546d85c20ddcaa646f38b5e1bcca3655a1801e007c0b3559f8a9e13ba17dd1a10f920bec13a559d8cf65364831559ba2b25122a2ccff328b245caaccc4c51129565e010801b01fd565620485b52ae21a343a8558d8dee1d42ac5c75526d555ee3368292a6ab0fc49aa43a5829a0f3c0d883a5060d3d161e7814d1e8a4d9aab8c5b50c0a1bfc3498750873f0b2c1ff83db073d0abe1fd82aeaacb0bc41b353058ad24c1293ac3ef24e955862498092aab7455c8a991c0aa9f03f48fc53658d9216340a893648f0f0f3caa78b4883030ddc183417d8b461e1a001c181000605f2a2bd457232a4e62aacc3810a3e4d9a8b0c2bb22c1555e26281deaaab0e44217555182ea4972aa7c14d22e5551e1f483ef1a11551638092d4aa83169469d553f819a0ae444a553b8fce1fdc1a0825704360afaa66c3f701b2034ca66950b0812332a3efc4092ab519263248604874b1f7c1d25521aa42327c1fa8cc4aa6745649c3552f88121bdca8cc7550e9954461f987e722ae0d040e9821b019e0afaa43c4090dee1d549ef47338e661e8215dc3d7290d029615d80a4a4bb0fd436f925d26ad543e0a481530ed9541e1f68418a9f30a3c31394c0a9eb09848c48291009653b63108216a983011410b534fa2ae454c9a183b923810e7e130919311521eac8e042ab829a4d3a153c2ab073e0a9aa46c6210525521e3cf889922e60c0c8b554358b2250d2a41c64b29815166182916aa8af0f3c2c78155037d0c4e1899112a8930fa420b519387ae16443cf8899232547061fd91c0a86b4d9c8898b0aa7ff010c0b0538787e6520a8c9d41123261cc2993c0af2b32444a938c0d319962e2463792710ce607ecacd517980a63e0a7a2c7a10fbe0c1a1a2c17b0b4a0d149c381d69e6b1f7c3d64f199e32332c1c18b309e330df41ba8b289d6f3adc665837f19e13ade1ba837919a939f6450841d26cd292e0088019012128aeaa0902e933b041c75147a585ca55c406346f389b611a427746958cce136a335c00d02c5188e194804f064d0b9600b800d018d09562d383fb03ad087e1fd945681ef0feca1a40d381a646c406980f7292619ac06980f7080a0f641c684310eaa0f6407b838d01a61014218914f05d2087c17281b504d2188c12a86950e160d9a34ac1b5056219cc6ea425581a60ba420281b504d2087c080899d13322f045158c930d9e0954a2c8a4b05610b961ec80f7071a034c202914f05d2087c0809547290e1a5412a87a506520c9c11782ad009e4ffc7a283c11a8e37543398a2a81ef040417280f7291a19ae10f810105ba39f2189d18728b50b961c980f7843e0c4c07b8c6f19e20f54a62867305ca10649af88052a32340a07bc3130cd60f54379935f01ee2fac5728bfb298a0dec339858d271503de379935f0cd60f5410f831301a603dc1f98eb7083245e44024eb787e60f5459d8d190ce61634398889722ae51149ea8d1c8de719ac10f831301ee034caa386f31d6e4b549ea832f29ea541a75bd4812ac91bcea408b908cd70c4c07b8735043e0bd408086f318ed0c4e06980f7081a0f6499342af882e456434440f781ee087c08081ff05ba40520ffd4ed19e2512459d40f7843e03dc5f08bc1176e2b94339837d038b19ec81840f799fa087c06983d907fe10b478c80f718ae2d4c0b8837d010219cc7d28ea5206235b479a40fb86fa3e9207bc3d901a60ffc2189589043e10b478c83d50cd64d7ca88868103fe056c0ab82af0626055c0ad80d3043e04040e280fb01ee0d220e2c3b905923d140e281cd0ad215b475b41c587720b240e291f129f23adc32585af24fa3152157c21f01a606d4080950f055e03dc1e0856f297d543e0da81012a1e07342b4856d09ae3adc26d84ef04ce11ac1a4550f818e099c05183c10aee3ada0ffc21f01a604040e3946f0ad215b40ff83b92a1e3adaa88d3c1115245e644c9178aa1f498438b94589d6f3adc1644f19aa1e31ba335c21f0202551c172950f019219ac33d86731e31543e0808b0b181228acac65507974e520464746238c461e9234ac6bf01a61014174821f290e1a549a18b71112e) (ReplayFast.packedGroup 6 0x3c6675d824f048a07a275cceb9048e41c275dcebb1e3208f412481e89e3342c411f8ede9d77421c83a82431d753b061ef804d00a252c273ed01b296a3a8a6ffcdff214242941278ec09bff37fc76a82451d9937fe1238243219d2dc623985f509fd2b0e1f081b5231653441e04ac1a2e2106a542c3cb2912557a53ec5a107da27ee2e191b703b127de1fb940293370fc49bd48778b420fb49f647e9870a0dec54247dd90721712270c08309c2122a295c59d0a551f5600b94a88f7f454c8ab8261059a10148e0442f8b2e4d321d2c3f703661f521adc40728710c1e077889483cf0e9c3a6417d82fa46bc2da81e71d6e100c18382c7032e4da21a2c3f728890c1e9f0817c83cf08845478a9b1542100c3a686d523ea1a0439393a715560dd417083f1043a4dec3f687d7054a0a9c12b8259019e2a541ed81a714fa0b841a282c71581069e0db835b03cd05f611081a707ba05f46748c2515423adc5eb935d07f6169c64b936b19960c1c16889fa860f309464b8ccb19d231a418387d710ed05f60d383dd044205f45618eb718064d740d98cc507ee465c1d28c57198a34241708c9303f60f3412c8b7082fb069c1ee8221085e1efc1d2935b15560b84547837507ea2a6c343821d02fa2b042d787dd14fa169c4cd834102e2297a3eec40126e91efe21781a707ba1f7475b935d2a420f749ae87bf17ee32dc78c85a7036633f417087e9043a2c2c0b8834113371fac45593928f7f2edc6198c09182a06cc3df47dd8fba069a3f4c3f5079a569a3eec221151e2a540fd83dd299a088454a86730cf6427a217d197034d0e9605f82d1038e46ac1d9828f052a013c9c041a7834e338a183c6872789069e2178e7d1d6e08844cd81a718ae2ea46018d092b460dd418387dd16a60b840b883a506811f7610d821d198a0ffc9cd43a5829a0f3ca9387e8860f315c64981fb1a120b841ba8eb71806568c5d483cf29fa0e945a983ff01e205340b883072a761f720d3c1a715ae10bc5c482e116da0dd49b29551174a15245d341a7a11637fc4cd842f1cfa3adc78c822113ee4d6c4fd8bcb034e2c6a4fdc68729cd27de13689f713f62f847b5839f193d422e6ff899b085e39f475b8f1926da422c8b98bc0a6db31bc33981fb275537fe2178e7d1d6e30cc5db83cf15ee0534a94868896e319cc9da499b9cfa3adc21782d1059e08841d247bf8b4e1a1c170954d0f7d0e96a908f191336315c5d48c9316a6331468481fb04b20b841d2499b93362d7c5c48b710e7e2de24cdc99b1bfd45ce0d38b0a933750d44cd8b1b034e327a4cdc7a7132e266c7b54dff976e302460a873f186510be73e842f19d230945c18dff22e60f6caaa517398d219cc33d90f09bff3adc5eb83fb05a20b3c6348c970f4f1a1c1e993ba885f1e9c1b883fd1cfa45cc21783db1bfe0e0c8458b0aa2e70b441678dff07064db456b4dff9bfe2db2845c1fb21151e9e3d383910135422ea6c93aa9bff0f3c6048af7029a37fc8b947a79cfa0b3c16887a7198a315c5d48c9316a60f3c0fd814d2a5a54248b947a79cfa0b443d38b6d21162dc23d3ce7d059e0b443d38af726db2c2c9b68b1a8f4f39f475b82d1059e50d42d383cf029a45cc3ce87a722a6228c9c9917b18c150d65db8bc117964db60fd8f3584b24db273ec2211571069e170814d1e6a39f411f81a69e6b0b841e7814d0d123cd41834e7d87f605c473e508b83f60e448454f6b8d0e0f3c9e088a9115e1e7c3d8941122e603dc04e8153029202cc06e8f6aa11719cc845543387ae1e7c44c94112a3e02a4abd4ec3a86a1d7a75bc5b7080250ca73ecec30d111f568ab87e70fee074c14e83408e7f1a1c2d381b305c20fd4aa6825911521eac3ea873f03ae0cfc1524dffa32a45ea62ad1910e6110ce2c88e7d22f508860698221020237fc219840d291510ce6ff8433044204048d785b505b63adc3a644339bfe10cc1108c3d176e30941e283ed29be30cc1b984131006455c9c382c718a9537e6128c3d078a2edc9038c550b4a46bcaa4915aa99b49ec9a381c6a97319cc6b94dff8442100c6ff85b50e9a088421982c7065e4da635d8fb69e333c646128af706ee30ca35dc6bb29bd49c62cb81cca4b7565c92d8604a2270cd47db435b86b60f02139d27104e51aee9b494e28867409c110840f0b7210cc39386bb22ea078c889949f881e240c1638198a2270f8c0da813f02724a740e346bba93e0884080911286b70d6c35d549f844210cc1ee93cb072650d6a1083dd2796103c2dc81e306aa45d444a80cd036a1c9c35d83c1014a4a740e382c7239d10ce21990269d6f1c4c0698221202a4f8475b53df949655e2972c045012149c600f801901fd496e6f9802301fd10ce1108101086646bc16d44338442100c219871327bd1d863b082968867088421983db2ae9444ea9f82d88d7704fc35d4dffa7c2088235dc6bb05e511ae170834587e60d12219c10108661044a4f443388662e4463b80d3189a11ac66a4433844237fc8d780d30442100c08082d7013610cc2da83c30e9a4b9492d8c691706325c5eb8259222653343ce525b8202313416b925b297254bc9384dff8442100c2dc81e322ea2254066942101a6313444d8dff2a7e026c1aa82c70e22066490b8011042137fe1108895019a313444d80d3080616e40f194210daa040416b809b06e2))))) (q (q (q (ReplayFast.packedGroup 6 0xac2f4869905360ad470c8ded048e50ac6b4402b8c1602cc0158ddb102246a490c886b108e49cc6d58039213655cc70c509b848e35a40918f4a80731cac3948015008a491c6b482471c3100ae0158039042a0a0c6bf4eb98e56506a69ece3d1a7a1a6c7138e9f1ce9393e027909a9a7b38f439385d50eb61c8469e869b1ba938f61078dd09a7b0ebc1db8d3c9ac73a7c6ea44a582460262107c4a5041d21fe12192aa841f083c059887f187e2acc0408b3e90ff21fc08d8db8841f18841078d630c4211742bf85770952457c425849d1d72136a43fc57708ba1884425887e893b0efc1d7849c9ac71c746b44d4f8cbe1812107c72b0ce902ce6a780b322f211d494b849f1ac502ce10780b31acb37246a3847b1b85358e1d783bd0da2510a6a7cd4f1ba1356e71e8d5908f2355a6a7c0b3041e350e6e484811a8d34f674f842c8f0348ec6ad84811c9d127608f81230529083e107806b0aee02cc2bf84d3016611d41df83af0132047c0918dc90f0211e46e18f4f093a0a523c0c7811ba128762bb887f8afe136a3c0c20f00d602cc23a857f0aee1884a20453b9ca2390423b8e5e841f11d402280968167083c3758dc2800f21ec43f885d0f02001c059420f88861cac39481f1041e181423881f10e521cac221820f0c0a193caea848708ea14ec6b195c91aa114ee0f88443077e0ef42be80451ed6085494792c5028600a49c880e6841f5754241848708ea083c6ad80452689083e31586270c1610e41db83bd0982083c02a807b00fa01c46a18d4f1ac2359469f8637097e358c33182a10a76359c38983652b8d14ee0f586ab067e179c224c7c50459083e2f484c10c56189c305843908920ebc2b7857d08e612fcaeb8045009e012c1078d611aca34fc6b18d410a46073c69e95090a7618c43318503013a350c6b38b9b19be287402f86ab2a1e179aaebc0971a8d57566e895d383e2188432455c78e521c9c32995c6a8034b2ca008888a333466407046558d5615021b1c53f0e521c9c32a83630e05574623c80e08c931cac39484430c91573e0258283022a4982ae6c75b0e49572e34d9060805b00b4084808aa4d7120402d926a9d3f1cac74f55c98e561a6c6b08e9f850a3a7aae3c53b0e0538f624084871c795716ae2847d090638f2ae2ce4f08f238fa433c4970a7a219aae1ce511c8211ec6af4e478c1618247234f3980de3ce2ae0c5cf0a6d56fe305847924e556f61ee81c6ab77019c29484668a830c0c2a04fef88560b52209c7d9049a091c7f743a587da0f141708413074a200a1ccc14f0e6641f2154c3eb08320e6415455b98d0e217aadbc4e501b256c2adac3ed0b4247faad9c3d50ce6354aad8c5a10b1227eaad7c14f05da56b68d18870aa33100ca8c55ab8b5a10040f155858076185c1044ebfab0a090c11e8ebeab4f08f41c555a392da25bc1b9896aa86f00c4a1b54c38506530a388c7090e2240e2ab5c3312ad556767f99009047e3a92acbc03f041154961e59524ab2354048a2514987de168c8a48224ab031e7c1764ed38b3e3b4c9ce51eb8b42170c8f59460aaff0b3c04d5077a0ee3af4770823d1d9141deabf8249048641daabfd089047e42caabdd53109b555e626f84e5156555d603791de8cd70064335532788024c9aab7c3fd072210b2ab2c17107e63aeaaa8c2ed0dce075aaa4d3670dce5112a9dc2e12aa154a61e586732712057a3ffc2590ffe4e4a9d0d3990d924e82a93c3cf037d436e03a91d883b70fec0ed50d9a1b6121c24090d8aa4308d48e685e92619547e44386e8aa37203420d5517871e55fa9e5c3dd2795534e2c494d2a83f0f84a0f42078076081a9fcc3cf27f11dde1238776a8770feca1d47cb87e21f2a9f5c5a727d50a6603982989aa716246a9551181de04b28f6c59f23da1702a84c53d21cd539e1f783eb07d23282a71c32722d20c92a6fc3d50e5d53461e981c09773167c2d08bb89a9b35342e054b58796545a065c017001a032aa58c59f0b42167460054af8b1217024fbc0d913ed52a62cf85a114fd522e1f69444a91301e493743b98f3e504405483df052a0ee49be5151a6fa50441dc9150a6e716bc26d510181b2546a26bc5770afe135a873c07b08e53c6678c85c2a1c33b6423c8edaa1b7436c23d90e09dab43ec23d91009d833b0422a4ed18b3e47fa767ced51d9e11e476850e58bd211ca769d373115d21268668ed32146439c42490e4a86b0ec41d38326a85b17148fd841aa81304f40b153ab83e24eaa9f6c5770afe1342927c3d9249d4f3e04181aca00f3a8c80e8247200d4f160db93ce86470f7c1418323038d4eee1e481c0a75707d4148539b8b0e343a112c3cb04494e1602e8944a6f740b4828824f1d554dd68e284530ec618a4195461d8c3a18841935197a32e11529b6c3ef15094da61fe83ff235947d62cf83ef23830f2c8fe4ec180a63b028dbc59f2859465e1f0815b009a071a8b9c3e12a7a0ca419381f12a0945c61e593fca1630fdc75d50a5931a02bc48f427b8bd250220eac5a104f60752838c07520e128ae5158ff2a117003c00680fea10f16d4a4e840f0a86078a83ac3df295d41c62da9385103610243a846fd88121bf4ab24f6b80e23ce602280949e3346dc0eb499d9e72267480d4ebb8b4209ec0eb4eb9808a54c2098c72705d204c20f4cebb1e323ae4120824d03d1) (ReplayFast.packedGroup 6 0x20dc283484781de134a409c5910fe621442a7864c8fe71e7c39b945f11f51cae50c872b0e6f1554511472b9432164428188510aae153c517864d8c9a170236cc3ef082d0d26013801d002a008c1a44669919a034c4ee465f89ca2312326c59d0b42166c26e8443088a255c26980ef09ca231a323d1952861140e3cf889905da140c8b5462f8e4e16ac8c0462b8baa379c2ea85c90b9e37a48c0461188824112228c50308a115f61a692f68a47199433482c4895305440a68b6a893b30845b1814f15d5015e02b81070912022a249d0d91d9d11361ea86730b121cc21afc3dd28cd05be308816e851b04cc91440b389424712025c3d7230a50c2015c02b0096155495a404ba38a00ae015804b2ba6387c025802b2ba602cc26e872b0afe15dc3938e9f1ca61a742be8e548097012c6e886a1016700ac6e6804b0cda1134059835f1ca20a346af435f8c42574c6ac84a922be212c24e835f1ca902ce226802b09263944059871f1cb902ce01580b30cbe00ac71586210e561ca40f8860512f207c4394872b0c42181400a8ff5004e008c6f9802b0486387c70492b91e9a08dc6c38d75059a040c46240b38166478c71583b7077a191c3258e5b108e3822249d5d31ba211362268dcd0056372425f8dd8889b1a6c025435f808a1a042bf85772af50a360e78db88097358c02541cf8926048c7b5404b9d723892015c7f300561174395857f0e5215dc39381f10a46012c31086450c0a00547fa869909a6226c15c80fd076e1c9c51b897f129d012e291828d0056012c7118eb91cd218440598dab1c1a1134ae7862b1af1012e291835f1b5600ac75c804b08ba15fc2bb86a11c1e091c6b081cf09a50d7e0158eb90a460a3422e80b306be226c31781831022486492586a11c1d18be44d8d711c02012c1238d5100d6044c972462b902605ba146c72b051a3904310862b0cea390a315c28d1c8200ac71f845d0e5615fc2bb87270d3a391470e857d8c8a1a6415c84d28a47117401593ec889b11741afc57f24b10a360158e3f1c3a3a7c3508e42839f0114426404b9b8602cc395872903e2012c310887f187d012e0e7804b028a00ac2b7857d051a18ac291844d0d420d7c731444d9cda0d7e2818c48851b073c308804b007a00ac21d80b30e561ca439381f1051a397c4bc8975189e1134337860510221a7431791651cd62174923864d1c1a39bc36c9242851b073c35081cf0c2200ac059828d1e9a35dc622816e851b00ac71041cf80561cac0e7941b1cc1073e0258c2f051a073c75c835f1cd1073e0a283af0ade02a40e78c4916d2053c579428d80960a340598f1f2b7e466439b428d8e2e1c647388f1f1cea0a346bf4c45a35221acadf404b985e012a39bce73051a35f21afc62106be0a3439b4c2f8166155461f487f92f2353a025c04b0fe700ac6e647379e9a38921afc6210e5619d46bd404b809600ac22e80b30ade30fc624835f23a20c6c256934702ca4d343f9435f809600ac4bc80b3187e4b74027845d0e561ca40f887370d92307c2a785571896313457995af16d221fc1af84ac90ff25e42bf857710fe48d4048487f875e15bc0479173016a073239bc04b25ba1cac39b8e6d0d42506c73947379c6e25e43958729076e0ef40f886210c0a192c32383671c2a39e419b8c2c86bf18846a7404b86be012c3908d9e86bf00ac6ca856f0afa148c31587191b2e1cac35086751b31012e1af804b0e2e367a025c02b1b2a1174059872b0e520ebc1de81f11b3a0ca443f8217002a011402586051a8212b46b590930c8a366a1afc3af0ade0ef42be862b29ee36742918c490d92307a107cdb5048a36f2015c02b0e6e129c617820f06be34f471e86090c6a02cc32e88692432311467bc05d25b5311639b802b094e35a2015c737094e38f4617802b0e16392c62293851acd1cde71e8c2f0056137405987271bd2175439b870b188b38e412782451ace33dc70b4737988e31142c4859f0b7a213c428915311321cec39b83970d361cc269ecd3d1bb9355e31a943c9a7b00ac69e4d3f80ba00bc0d2808c9a7b1c1c6f14cf7894e3ce40918db8985f00ac3898de290ff31043648c1c8fe7011418d80399496059a015c0b31a7a00ac43f80391c8a1c5c3908e471c0e36ac70e403980561c8443f87f3005634f405983af076e1c9c01c8dd90baa1d6c2168dab185e38146aa824724d656fa617c60b10c236d201ccdd90c161b541db83bd00720da46de80b30072218461783391b4530be36a85770afa11742a28cf70a5236943098da690ff1fcc0158d3d0daa083c22e80b30aee0edc1de857d1cd61c84717887f007236a42a2836925cd21fe71786d5076e0ef46af8d811c1a211e1b3824324291fce0158d3d0daa083c1db8727077a175438b84a70eb61c842aa8411108e39ac7368d5f1c5e36047068367048621fc19b87c1185e1fcc3648386908f00ac39084a70e2e34f431f820f0166391c7138d3f1c8a355c714889b049e19744349219108d34fe6ec8dab1136386c69f89449c4f00ac38b8e470e42129c69e820f0166381c7138e3510c2384a713c4c51a7e118c4a24e079c0e38a4430c06910c136066d58e229a7f01740338d3e908f02cc42392db00ba34fe0318d3f007236026d5c72b0e4e0ad49054039808a129c947402b9a7a083c7388e771c9a389c059872b0e4e)) (q (ReplayFast.packedGroup 6 0x1104067810f00fe131425644358552153c2dc8435088e110c37a85451b3e16ec2e2885b101a00549ea8307242613bc6ce91d3135510d626e884711790aa6013801d086a14bc46985710326248c4a782a911ae23c2154c5b5129e16843938443088a1fac3d791570fae200c42785bf09a6134406780f10d02239c46389e90552269a473c9cf0552268a463c377118e0f14a2448d791da239c4808373078a566c9c345718ae24f823f9d48b22b24ff22b8d493004e00742b881950dee17dc39091df06d515c622384430dee16c42a288d30a921c74390854f0a5e10d446b87270812524c2dd8015004e059c483816b0b121fcc26e85c5109e455c2cc8571038e0d5c08f8121129e37fc2e38970920f110c22091810396501448e45718bfa008c2b88599078235ec13548d7888e110c2d8854502d61c9c22283ad0a7216143f984dd0b8a213c8ab894f0b8e28223f9c443088a134c3f980cf03aa25223f9c7f30886110481e904708f24142469c7270bee17bc013801d002a235c1d383ad07c2234c37b838f1aea475c0ca92070a921c5c0b18fbd0655234e46b83e111a6009c00e81931246245448348d38a06234a46bc8d7127a245447d493d8e4e17dc2f78027003a005420486f7071e35d48eb82e9032a152438b8329064e50547de49158a5e10d42218027003a11040c98923118e22d42da87210e3a24f448a8fa91f4e11e47d6493d8886111422084e9095a134c0898f0d1f523e9c7d28fad1f560e1478f491593d622ec4a448d78a5e009c00e8915071e064c49188d7003a009c0c98923116a007401388db83263eda46bc8f111ae23b446d89012a66511a491c443088e24f248ac52f122a0f9c20488fb1246231a49ec5b10dea1512491c92328fe24f2491c5a10b12470248ac027003a0b1c0ca8d750a5e46bc48a88f111ae240447688e1270e45648e94915858e009c00e81951aea241e45a8fb6918f250c4f488bb8b12559245ac90713ea05cc49e47eba40a22d41f689e88c2356cc48a452f803a009c3aa8403058e0654a43852f11ae24f44838fb68a5f1d548d7948708060b1c308852f07e63602308c90111da15760bd8fb68a5f16842da95190daa1d5420182c7116a1eb48ab87eb0ede213c69e861102e614bc2ae85c08c2327d4a3689d48b7f137430885be916b4814a2289f48c23161449181b5230110d64a785a11c0216d46d58dc708061d549d7952f2a320b1c26286d50c220fdc70288b51176231c9028171086a455c2ae91be8c2316d46e395190daa1d548d78403058e54bc700894f0b42184447089bb134e455c0b983f3109e16fc2ae84349c0b38042d0872701b20fdc0ec9157109e360c8c085850b7d371e7008dc71411380626e8daa9b8f371c4a74df38b160f24ada4dc78b120f2cada461188064f848d786108c9b19342e24dc18a06245a6d5c5b5088600742228023245e13426d4c5031221369e066870b293922f627284df1179367622184411b3a3bdc23c8da589023b9a6cfc71d0e1e50826cec4430882443439591189b37527c0f14799a0fa053c3cc4d99888611048238fab205a414481e90591eea04cc0d092949b2f47ec20b4d7d836e35f26cad4251a89361e20782c69b030fdc4d34d7f87ee5522491c58b124535f6393958e9ae335c476a8ede9af7009c00a83e3017e10bc0b381c69af350c48c893c09aef0e347844d5987b235626bac2e90812513a6b8d0e10902121c87b4d6ba0563a94240902e9acf11ec7564d6387a246149cc4d5fa30e06fa6acc2e9071a0ca21b2c2e9071a0ff41b24d4f88024ec269ec393276d31168d185c4985f0fe48f64b6b9d6608fc8094aeb89ca170a520c5031251215e42b959c9477214444c9398945f1024a8b4a23a2a628dc9e0894e8c5f06d42ca862e93bb0b2c8cd491d8a0624724c8c673132125fe200931092f30ffc91c47bba4a20cdc3dd838692af4b8c283463f8c7e56ea483c17102ea255a466c5b52a311cde2d083f31e3118ae28189228b9b102c8ae42b98a061cdc31585570b9a24742ca862f0bfa17dc2218445088e16a42c193ed09a61a6415c8db8902716a49184737836a248a2e6c4431026233439b8dc708ee1732466c4431b9211e443f8dd08e6f233439b85cc902711046e190451b822332281c50308ea110c00e80150882204c43f8907207640f481f84811d4e02540919016920f140c483847910fe11d423d8ead003a00540498503102621fc483847908f63ab48288123203925d600e8015012d241e28184750886204c823887f2092121c7548443003a005404a8123203121fe23a85f70bde1982409c5030e6e1c743f9c44308821fcc81d847d207d1fce23b848320911cde2218441208a11dc827472b890e38ea323c64705d919a60f681ef0f9118464d389330eaa4e1c16389ba8aa30fdcadb45038aa2140c308872b037a19a439b951d1ee91cde51d814f120d19a628186110aa228eca2b866909d22862308c72b0b9b18ac6e58dcd119a416a2a8ca190aa217322e9c3d905d20e349be45cd945e140e39585c50b9a286442885030e6d17363958a190b9a0d242e287f310a117364098611088217342e98dc31b824602409c44120791cae50c83d70b221cac409854f0aae15545208907147613cc43f48cd8ba2172c8c04847888611142db884690ff41f40a7884d8f42) (ReplayFast.packedGroup 6 0x17f42f7801d017e19d47c08502803b1504159851b09ce0d2400e857111a6170c4279153002a008c03385f712c24e4c9b889328bef0acc28d84e7069200742b888d30b86213c8a9915700ce110c222865f0bee0fdc9c981d703b224340b980cf26e6291232fc2b30a36139c1a4801d0ae2234c2e188510f3e213c8ab8023002a0b44a1d890d240a4fe4500914f13c517de8ab8443088a270c47083fb27d651142d789ba8a830acc28d84e7069200742b888d30b86213c8a98023125224449c9943b122d146e27385890691140e011801505a217f42f780bf0b7e35ecade867529310ace011801500ce1374221925f269a0054221806709ba135407880cf088a13442da859b003a36a45208dc122aa03da00eceb7002b231400e8023059636dc00a401d8ae2146c0da801509ce0d2432f85030ae2234c2c485c3109e454c51b93931365005601183db00ce17f42fb85ef003a00541658261056619d445e85408a07139c1a482a90a06139c32f83488a0728dc33e85030cfa139c1a4858910be0fe44d9467d8046019caa7451b89ce0d24272858914820b5c6e045038d0e26ca26dc2cb051d111e040810e804f0ff4013438d871a475a220c59f27250b5e1fc95b885670ffc16582c0846f404483282a11e7d086605f828e835705c439b40238046140a08bc3d320f9009e1c6908e804726442738349055217f42f7867703560f7433e84dd004e007400a8023022e086406388ed2b7a059c1c982d7056646c410a809120ee240210cc4e706920aa42fe85ef0cee06ac33e84dd004e007400a802302460b3c0908215114a08dcade90770726059a08bc4e703560f7433e80670886009c00e8015088a111cab7821909de3adc0c9844109b6045cade81670ab20e4c9758544888316bc2ac421987ba19f410c84e911d908660d583dd0cfa009c00e80150046045cade81670726493c2168401284506ae1ee81b50882165c8c0891526824d7c33e919d022e048400a85ef0432051427383490b12166c33e84dd004e007475b85af1126170c427885322ae1e6c28d88fb2ade06aa48ac59707ba008ca5f48c787f6511245acd49047e0934863487f96d640120d5c87f116a06ac7d983011f3d0b8e83d88c7047a0b8a483c71d20d9140e2b8867d09ba139c1a48a410b3e140a480c965177256ca308d31b0135140e281861091db019c22180231e5a52fa3ffc3f90ffd15c62738570914b25944c189690ce6167c45248e79d7e40e233ec0670886111426885b7129e110c03384d5019e111426885b509ce0d242c4940307f628da2e5c59f2b65045e00a8023022e031a220c5fd0bde19f40158443088226447298df51c8639d438e87210e2e39a47188e7306023d5a273c0670886111427385cb0baa134215ec3bf0579139e0338443088a139c2e78f12902711f42448ee489cf204c2e4855712ea139c48e84430882359448091809027019c40944e7a6f24cd400a802309ce4d6c06344e7a6f20f740e581b500ce110c00e84450882008c40985a909b6139c8c080ff14324b349e5872311e1235e2c684f302a24e82463d0a10482433a43fc937240a2722430c21d1f41211ea17948a8c5f0f646bb45cd81da1732315cc552781019e033857100ce18bc31548218ea6175a269c3ed02bd06ae45a81aa88930b4422444c387d61062224c3db26c1019e2fb85fd0d32130c221844500ce16a426980f10892007400a85570126231450c84e31b3911262fb85ef1c16155c50c42bd80560a42033c4c30bee17f434c868100ce1c741a482bd0cbe416a15ec8470886111407884d30b361124391957e80cf0d2403382bd0cbd190e1fd91ec88930d242c488d6857b130c22284430bfa17dc34c80f109a6166c1a48589108e1a0446385c080cf21fc2fe85f70d32130c423829b088621843ad870b0e2e1c8415e80672176449c88c91030c8601a4925833708922082033c29b088611049348067221a447487f90b90c160cdc12293252482089a15ec5f70bfa1a641a485890986211c3408443088a0af4269859b118e16f22a0cfbd0521019e4768441218242bc85b90bf0c161aac2a08f8511ce251422f805d00ce149476294691f91239e2f780150496428c4738ff891db0a6c2f780151bda09041228ff9219a239e165821490c30a6c221911f2252239c8618ded10c209148998713220d239e15a90e890c3110488a860b0886447c7328e67053617bc00a8ded10c209048838ff921d2085410b82b7295521fe1a484c309be21fc473870b0e42130c6ce8475003a005494792c51b31239e2218441222a447c23c912891af17044279153146e47b49e088ec8987130c47388d709ce173c2fb85ef0886110450c89072302245433088f0922b007400a8092920f17dc2f78443088250147a88901888611046ca48f19ab6570a46bc5f70bfa1a648d8834909ba1a0446b48ed87de250a473c5f70bfa1a6434091b109d613741a488d7918e1712469c59f0b422582463ca23109d22f601583bf075e0b2c1484847888611142db80fd09a51fae1ee93bf0e3e4d723d7c2cb12f119362c385c08b7f0f74216457185520d2221ac3ed07921062154c027003a0aa42dc840f086a1d546cd443594120aa418384348a5f03b444a44358552367c6d38d7d0b0a10d432688550f1a18ac2dd85970ab2197c46288950886))) (q (q (ReplayFast.packedGroup 6 0x24ba6a1c673122535063a98d869a7b0fb41f7895c99ef0fbc5dccbb92731333618095128f9b16940b987cc98ab31546668f93090a3e32666c47b08fe3e3a62ace871d0a11dc7444c4186ea0dfc4f24c1d879e55625dcc8a3101a140a5b5c013004a07dc0f88327064a1b440b1446b9006156c98b4349930e23740a6891285e327443648a1e85df0dcc23542c5880a098416281b507c60f0417782f1069202e4060802895e301cc03d92fc958719cc5494aa995523a647e981a51ecd2aa65548e8903463e22554c1a1033e3b72522c2e312c51cce39982ec948350bc0eb4a378b1a1fea511c3ed29fe440250ec40b252528661f683c9229528260b98eba940303bc99149f58d0213524d3c40b134d27ae06c9502904316ac41049e989ba4a0a4e7c3dd0b2a4cc44e781ca93c716dc4ead15d22ea219a4a2c59d0c99007e00f80191289273ead5897528a927261e5938908310d2613082bf23120d2414747578b561d5c201874c938f0f246af801c93870514ac049bba2ae171a3a4c5b10e9126ce1f789ab878a1644aac49a78b5a4a4c00a81e28f9b0fb43e681d68d2705cc869468d8d261a3430249a3a1321aac3da88850dd1264619c83352155260e7e683371f89232611088c892f30a2433b49758142012400a4971a2ba25a61d381cc90b317cc1c782e90bea17a442c49658dee5172083d0591e7e041c75849618796541a4a7c4f30b3a14b21dec3bd075e00ac19286d28efb02343be940e8ca3194415a857d0469005600a8f0a86bf00541af4949802a4c9a4a2c01522e524de00a907492670054a9e4927802a2b0a48ec0152a09245600a892692230054ab848fb802a565227dc01509f51b3e00a86ce8d23005434848e1802a4782462c0151e6103e600a80f8914b00548b746ff802a1bfa433c01528cd216600a947a90370054a3847f1802a4fda3ddc01523691e0600a93908533005414c4777802a494a302c0150c0900a600a8028849318dc02d860d049200c43bb92df0f0202341bb8f4326491e0630692628eef18dc306824925d915fe02d8777121914ee2d8921a870f001c3654363820e48fa12dc38f23ad083e28c8aa8806f37a438580370a76231448e8363041e37a401583af076e0ef41b3825b070e36d42bf806b258a0c946c68db11b7a501c6f1457f9aa2122471043879bd217544628363123a14ec01b825b076e0ebc393842d0eb5096e1de83b706ce083c01583af0e4e1c5c19388fb04b617543ad8db51b6236f46f18ddd098a10440f58637122a0cdc3558dd9070e271c666868325621fc212dcdb50e2e0ef41db83671b7a37743c08dcd00ee12246a3811910ce4b346d187ef1b1900de462891d06c637a438b870b041e00ac01b84111b6a36c46de8d851bc6245403087ba806f1c5c47d802b077a0ebc19383b70e160d9c10787271b6a36c46de8d851bc637740f58637122a018419b86ab24a2331c4e38ccd0f7a089442192b1100a4264101825b234200dc42c453b918a24741b1820f1bd236d46de88a50e16378a1dfc5890b3e35321b1c3bf0afe231449b83b7077a0d8c037861310364c2450e4363918a238429d8de9123a24dc38b802b122219644a2836324fa24ca4a2c02b077a0ebc1928da31646351c0cf8d8c926700ac4a28e2b1be2395c72d8d931266503a4a2c8fb005649cc43588691086486467b8d4b1aaa48346a048e19bd2231401583af077a4be447088f18e2e0c9a470cde9118a24742bf88e10e2e24dc32c802b24fa37246d88dc3122a3f0a470c3b7077a014428c84590bd2475400c813923761c2c1b4453b8afe231448e89370cb223846a183b7077a01bc40d92f5094a14ea470c8e100de37a4462891d126e196447885d525f614ea478c3af118a0edc2168de90e4e1d6a470cde9118a247449b865900560ebc1de8e1b11c223c23c0cdc908fa37322bfc8c5126e15fc2bb83bf056a4b021dfcde9118a247449b8659075e0edc393842d077e386c3ad802b077a0ebc4628de90e2e0c9c48e85d50a9a154c3c08af11886310446b8c1c928716349d048e18e2e0c9c470920f1221238648e8d4318390efe46283af00560ef46f48717064e01bc962891100560efc1d7809700820a3c47089231ba924f60238454926f0ef41db86572a12500240dc81b06d24732499d1c7241924a61b99448922b24546de49238ce6319248ecde90e3a3742157c37b055d245e021806d027206642a38166922b0c046ee4911805624446f78dfb0606363a488d23706020c146c8490d80b650da480c11d013123ee015860d0c1237ea29dd5c50a7523b62f8867491c300ac1df83af2851234e0158db0918b1c846f448bd8086484a452c3b7077a1b541b392148e6f0fb41e4858b2a02070236cc3810fe519f68e991592965197e27291fe8bfb100c76345f780a63d3c7fb8f828b9b07ec13b44a9802a02ec952449d9f4a3a940cf8f6e888b12a424e4349802a189ca0942b980224a1a154c2e92685005600a82b90691019e272942c802b00545048443055224342c4806710b6203420d83851305110e2c491f480cf019c22184450b9917be2c5945323f600722e6c5c10b8a166c26e84d08ae313942e245419e6e214228dc261059a0b12281c3c50702105a273c5b30b990ace2d5874880470fbc2c4868723d900761e486d8802b008c00a82d107b6) (ReplayFast.packedGroup 6 0x26d229fc2b70d021d0c0f990130bf2180c46d83310e061c4429f911291b70adc340874311b626144b548db936a0cd437d89a4866b0f2c0f9901307ce0a6c206840b080a08b4836853f1f6e1c4419a89fd1272452ca304711856e1a042ff85f10e2219d4a7447c3848208f4388905e845b101420581f32026006c012822d067e236a116c40508160f2c15b81f3202618f41f389fd127208b4a7f8254845b14940f9901300ca08b43de87c10f86210c422881f0dd256ec2ec904f08d223a42a481f1200a17c400989ef08b216345dc90452a52565a4dac1f3056e1a043a190130bf2006c012860311c6102c202819d0e063edc836833f13e624e40b988e891c70c244b347478d3627223a1c40d081e102429d89a51262006c012819d0aba26da184c2b7199a416c34e88e320c50ade15b9067074e1d0c21189b506111d0e15b81f3201e0e9c00d80250e8e103c204874320ca27b419f81931f611d1e3ad82f10e4207c40fb88f0856f0e9c0fb81f1067a0adc3a2875b05e21c84478433d8bfe17e42019254856f17fc2fc9027056e1a6420182d50bfe17e415b86990e8e41b4204840303e20f9c1d381f511c60a5c16d81f1200a07cc8098de5023a04547598f41047e0cf24dac5ff0be2353219ec96f12ce25b414e833d0796489c8e949a188e613524cfc2e124b926660f981f10e3e485a4c8c687043a432a082c3c907da16846f98419020a53ea4c6c3c50cbd26261f78ed0930f31044e583791389261620289e49307142c922496b93521a1c509495989ca56e24a5c3a703ea07c44718297023a2426476897691ef1a1c8a048ed83e607c4209871f10ad238e2ff88ec919f0f5c2c49591060a2a1245cc3db111707cc0fa81f71b66404c6da9312908f10ac80947ff92c60f5c2c481f503e20f6c4b382cb051e4eac054866d253d1cce36386c30bcd1c1e0a6873282c715340b14313958245ea0f3c1f503ee375c6ec83c082c70c4c17887530b56058c0f387fe82c7004c01281f10aa6058c38347ff96d6004c01281f703e2154c38d944a8fb30cb438d83248e0f1c4c383832a86271f64178831306e2247c0f8859126da089435f880513860caa3ecc31312120e144c0431385e217e430183130e060e3c51982f1123e07c41f783c90b221ffa189c2f10fb2247c18983df05e2222c48488471485222e1f7888a908f27f40ba873303ee07c40a2814f065a1b4451e431385e2009400d87d90332247c1e48a270626238c69e88b91212211c4ae48b9882e200c8a9935711d21fcc49c431386260fbc1e48591082e200c8a9935713121dcc45c431393fa267c46783e90625238e2d682f1123e4d4c0f194e7074e28cc445c3c903ee07c42c88427292e271a3ffc42726ee271a3ecc1f3071e1f641b546938daa1a4a39fc0ef11250e765dc839d26c9159617093648a3f1624aaf44278aca105a210c3c90a3e55a21a4c2590d0e1e22184c34908020ff418483a703ee07c41c983270e7e10840f984270e0a026a39fc01b004a064a213c4270e7e260c7e5473f867e26448504427a1aa26447e6442186920c241fe896d074e07cc0fb81f107260c9c44582e286130d241ff840312960c244cf89850842258a184c94b06920ffc201830913be27043ff898086130f544a582f1084e0d241ff873f1342259c4de82e103f60dd418488e28e7f252c39f8421843a0d240f990ad084223da39fc94b06921004495873f12d523de213834907fe100c2ff85f90d3223da4a5c42706920ff40f981f1131227144b681fb21064204210871505c523de2ff85f10cee352c522868721ea1c5487948e38b12537a3ffc1f303e208740fd906e884f23dc1a483ff07fa100c1f387ff0366168421389df133e27f44e083d104b20b843e487ab240a242246ec5a12201109e3ff8427069223741fe83ff134a100400d80250326237c0b88fb691bb23dc3ff85a127261ffc1a483fd115e1ec446e89c50d12238a46ec34907fa27b445787b1115206cc1a483e705c2553434488dc8fff0d24200894a884f0d241ff8403080217fc2fc85f124ae19dc213892f12ba352c4984427931a17fc2f886770bf20d2492b88f707fe100c21389df1a962682213c3d50b4206cc1a483ff07fa100c1f386c912b2109c4da89ef05c21ffa4acc3d513fa2704170844d1227096491244278bfe17c433b85f90692495c1ff83fd084e19cc9f189a4884f16840d9834907fe109c226889722a64d5c2a489b691ef0bc41a483ff07fa100c2008999148e25644fc89bd0e7e2762213c2e107a21ffa1a4cdb906910fd6339898c87870e4c216434991ee19cc0fa801b004a07dc1a4914f07b223744c483c1036e24bc0c98e0286930f0c0fa81f7069236dc1e04349884e0f74009802502c20d247bf43c391ee10b41e183d907ba35544c38a450136244c0f981f703e21d643aa87091332267c1b3898907ea167c2c88d511152214439e8d5b8d3a170a522c1f303e229126aac67311ed287e339896291ef17fc2f88677203d1b4e339899885e317c400980250c0627442a986d302ce0bc447b8151143d0bc61788f7a8fb307cc00d802503ee0654a4281988827104c3ec900d047e3fea666c5f90be207cc0f890052026090411f905f1ea23aca17fd00520720bfc6664d518f3e226415d94589a9b19d49d54d4b8d0e19cc8764d478ce6)) (q (ReplayFast.packedGroup 6 0x41a43049324805b017423a807f005a400c486849b20b215fc083402d805a00ec017402d848e18dc02e8475005e40dc12490252006016c0168f1b05064f64834836d10d2486423a924b091e413202dc63700ba11d4059802e805b016c23a802d03a5022e03e808a83a7126c82c40b38ef61484436836d20d1023604688a720c9023602e849b11d1022e02e848d20b21f0c044c8a720490176907802e807718b4727402f920e4174017903700ba00ec127824b048a3ac48018743202100ee01d904d00ba02247da808b005e40dc812890720ba3df404690690e221fbc7589011008e184c99b9065024623a2046c05d007641340179037120e41747be922d0a2e3ac494b84811a7e1edc801405d807641340179037120e41747be847509423ac4127805d102d0226044808b920e417430686092006236c8344089807641340179037120e41747be871125ea3ac201dc48f108a123c0179037204a241c82e8f7d0076092c0448eb1008e48b4834808b1f6a1fbc0d090110716195cab5408ba4265424091864f0f864162044c089005e40dc483905d011640440598248811700bc81b8f7d034a241c82e920d0f6a1e4424792a111123ed4292805902661e5c0bf4089805e40dc812890720ba3df46f086350c6e18c4826901120ca123c36792a11112184c15a90031f6a149475891ad241a01640cf8133066237aa017d025120e417401780538c6a238c826402fa04a241c82e8f7d1bc2378c045901103ba3ac4046802f2006014c31682810d9e074c7a68215209a01d403c8f1b04fa120479f8fb50ca2040c0cf8088811b022c80881dd1d62241c82e824d0119077602384a125e10236046871b20d10236812808b2022241c82e8f7d040e1ed43c881dd011a11d4240904d234e4b2c44492bb1f6907767be8207108621ac4838f2b20b9022e483905d1efa07ac0459003048207741148eb100b609c40268f1b0e3641a410387b50f721dec01692a720b23cfc5a188c884e3022c801890720ba09040ee860d1efa09c4834876b040d09c6314851708b508a67be803b204a011c250922d26024bd404b890112e641a479f8fb500aa3c6c103809d051907760459003204a241c82e80b3011b3ac4023808c816711d4483905d0482086c02d84810912413482c81dd009a12fc78d82710f6a4594059822884e33df4103820520d2467c83041dda04a37846f18d5d20c2077413682711e364af409082378bd24afc17291f10a26086629b847283bb241c82e82411efa00ec10d880f0f6a459411484bf0167130411b408b8dd6022a046c475012e1294038905908fa4132045c90720ba022c12380b31d61022e81280530c5a08546f0821704324ef48308f4d1e364a6c834890720ba3df40458eb10942129446f408b8c12016c01a865d045621a4436833122ca1dec114808d01164a9c14d819f02023cfc7da81dd04e523a634f905891c718dc318901120ca01f44534817902e34fa46fc6a120b1236e28b9296908b47148014089811241921b1c47f06c515fe812857f1e36028408a9299108915fe0678ddf11b63ac424481090d3e15fa46dd02500d604642508f469193130482648a5849e3ac2432c61320ca40dc12590031ada572a422c6a120c11f0e34f90648f8307840ef856912d11e9e008800d03311e960998339034205fa3a1c04525e1050e1a8834b02851cae1ea8ac10e6111ae1f6815f08d654a2394d5ad27f11c4612788648dcb0fe43d3429f871e0a7a1dec72907791b661e286d88d9f00ac981445187b2353a01ec03d08a11ab6241872a8c33261cad145d986ee54ea2aec0431e95007e008801e871b0ff41c6453f871e35d21e6c6192b2d0ebe182958483b7169c0ed434f8ea6259219fc62129810af61d782bc867700ac6fa4335805637e2184c02b1bf90bee1e682fa84df09c4137422383d6088a15bd17523050a863ea87a4853f1014367429da3923b02116c4091221086601594aa84070f54a9641d9871e22920e9c02b211906769af9196826b100c3aa82c68237365c2e040ff83ea07dc3938403078101961f18218804b0fac208829b00ca0094a1c81f51bd2379c0fb83c1204e07c480284110bf217c430182d9126e0f8c17889d1123e233c464402583e6404c0f890051bce37a42ff85f903ea006c01281f700ca0f0407f90670d3216d416393e10e9a06743e18fb71256046c2d28a2682370f2c8e9880322ae07cc8098de507d6076414e87f7067625b207fc1f3202617fc2f8801b00420a848138f4101fe046c82d869d12f2418a032c19305360adc340801b004a01944b5840f081214ec49f89e5141a06742ae406583e6404c15b819305423d04343829f1bca1a041f3801b004a0f2c18491d3100620148ab87f7113201947db81d303ba2574204853b033901961e582b703e6404c31e81f1200a019419d813525be1ef43e08843108a08b4836871105ee0b9c2ec86ad1d6a080a116c6b10dc9064e0f990130a7e41b40c9833f045a10144714193856e1a043a18fb711b640e40c983351369064e1a782b7003600944b5840b03250cd619a88e291b714fc83682b70d021d0c0f990130c7a07c480283e7047a0cdc11387bd0f82210c422822d080e101449889a9138209544da91570a4a200c37488df02be140c2ec8202845b14fc83682b70d021d0c4d289e5045a) (q (ReplayFast.packedGroup 6 0x23820f3c013118903e600980f883b3004c0ec41dd80261bfa0e9c01310cd073e009881a8327004c3f8418380261eea0b7c0130f01058e0098298820f004c3024029802600a206fc40d081208d2009c9770026037c4cc801303e625dc0f882e30e3a037a07fc56903c5037e07f897681671bd4a4e405789be56ca012c59326f100869ed8021218a08fc77e4021849a09047644013802625da00dd1532785004e01285ff0be207cc07f816f00260b4421484230cee0fd46e980df2315004e0128057023a006c0c18012803703fc02b816f0326004e012805702320b5405980ff020e05bc2ff85f103e607c433b875b05e20fd406f80130e2e50d2009c1f3002607d400d80210592249c3408163127e246c6bc8a128327009408c81230bfe17e42f8860303ee252c16681930d321d6c26b893705e1064e012894b03ee17e42f886030e4e24dc012894b03e607c40c986190e3a28aa0c9c1f303ee55f20c1c1f503e20eb43b0416f8e4203fa083c025236250e44a582d481ff015c0f981f1020e03fc80241078bf217c4255866081ff417c1209012818722d46a49079048e4272059c1f303ea1034a4740958b3e01f2045c3f912b102261fc858912b101f627295b280d30f7c098405b82d65282012c0250026006c0488908804b01a402d88c100fa00940b18a04804b0884272905b199a25bc82d8ccd03e240146f48de703e6404c2fc85f10c0607dc48f80250326462c94e893705123c744e89063040a0bfc46787b506e20fa48b2841b044e202431b863d0d4d01f602d8069036a0f8c50280250326552a034c05b05b90176272905a80b7016c1ed801300420f7406184291182429478e405b811602cc2ff85f9012a03fc34c805b1302259c34381e680b7025404580b3231601a407f805d0bfe17e434c81f300fa016c5198687135d01f6215807c80bb24c44ae892b00ba10ac04440b3812a01a404580b30856379a059c1b7125624c4218805d0eaa257204ac0690bfe17c41658677012a06dc6a38dd2812b17c42ff82cb0cee01a404581f32316025405980df0ce646c449740df8676383c11e8e30816746c449540958be217fc16586770856022450f8e7480d3022c2ff85f1012a0a6c1658677016601a48c58de90856222c4698dd51b7a19cc11e896280d307c40da8dd31a8619cc369888b1bce36bc3ff842b00d102ce04580b323161d646f340b38eb237a204ac1d1011623042ff85f90be2180c92d89af01b2360c6c2918a8117180c2f885ff080217e41ff925b08060ff419e841f08462304308808b012a07cc49c892b132224c204ac8b9012a03643438f62812b07c44b39039047a4012045c1f313fa25744e0898101b208747a9408983e6004c00d8e19061208fc0488d6880fb07cc00981b7231615dc70c830903c608fc7a58d6880d308f46dd405d8bfe17e40f981f10e6a1a64343805b231638cc708823d1bed016e19a8e35047a384a02bc1f303e223b443f4053a2ae454c12a938d28c10116803871f204d00ee1e582ae805f0d741ab83c0805b07c401482670eee3ffc8ef401780be0274848400f920e41740169043001e121c758848320b211d42529024801f241c016801720863ac4019905d001e0234435400f920e00b481280452086003c40e905c802f4094483905d002e418446f84a7005d005e6b69003002e4194309901100ba00bc24b803a802f241c82e8057005d003e017890720ba005c830805320ca003c75880578d3e129c82c400f80ae4044483905d1bc2378c127824d204a40dc007900280af241c82e824704823ac4034900280a7241c82e902500a6404412382411d6235b48014053a04a241c82e8de11bc6014c0078613200609347584017a04a00bc483905d002e40441238eb1094e237a00bc90720ba005c801824d1d62184c04a4017920e417400b88a70129014e483905d206e21944524017920e417401690431bc2378c00b800d00ea01bc03e8f3f1d62413412790370502014c141827d1e36194402d816e80a70a041088215061e17a42f582b1046a09ac2be402f805e3ac40298de31bc2241c82e9025049e40dc1239011049a400c00790610d3641b48328089056a4e0c0068fef06960d34140877e801f189c14293bd0426003c0068317061e08e415885f304d615f48e64053805a410c483905d0c16022c82680530cba238c8124053811641340169043005e3ac4019890720ba21b43bd805300ae4162029c90720ba022c826805320c212fc04ac69b20c9014e0298f1b1e1e4092029c90720ba00b4821802f1d6221ac8d4886d0ef6022c8268183254e014c82c408b805a410c0178eb1120e4e1482e405780ae3cfc26787c280a7130479f4045920e014c82e402f805e4044483905d204a184c83284a511d100be0179003008a4184034cd6d204901160179003008a241c82e802d20861a848129059039e048c826809500d246a40b78f1b05060b92034c06910324b6a017c90720ba0904017886b011502368d48dda811700b4792904280bb00b4821890720ba0904793405b81be4192017d1a9005d00ee925904c805f00b484a9042805b00b475884a100b900b6017802d093e4172016c05d093600bc82c802d0a324ad4801402d805a4044045904d0c6a093401883631e7e01d40469024805b00b43bd886d048e017423a802f0a42) (ReplayFast.packedGroup 6 0xb749a74075822201d448288d10b120444482859d087e10ec0b486d50a561dbc42981110b8224120b4c111120a0d7c0b48363121505a60888905087610fc1af852b107e167421c843d0ff606cc72c8e4902d223521afc35f12160444482859d07f21294245457587ba562a252c16b2546242a1fcc111120a167421f843b0a5a0fe43b781b310a623542de830709ca22ca1afc111120a167421c843f08761b7c475835f11fa129c47283e1071e12940b5894f107e20d42838505028a1afc9c744a585d204444828369080e122e25288d486bf0444482859d283e239424588ef06be0dfc46c43358a6e101c2cb81df22ba06142ba8249066a159a29bc0e927e5129621f843d03662f6a245c111120a507c47283d10b3a10fc21e83fd091623540d983fb0ffa14dc45788a1109e1cf46ad873089170f7400943638b3a10fc21d852b094a1dbc1d093d080eb15fc0b98075121e05d448c840729950d7e2c4815d8796057203ac52509ae16742bf836302e605d403a835f087210fc21e858907962f6c0ae848b1b7e068428c8d8886bf05ac4a089e7080e3cba120c3c50702057621f843d02360e845ed407587ba05cc0b580750396165c254895080eb05cc4a6816b02e605741af83dd02ea100499f81e300ea15a4120919d13e20454ab7415d87ba05740248951039a100407f435f828a05ac0b981750b3a163c99f8951116e4d7c49a94af10a61e6c1af892c8b1f05ac03a82412b52254203ac16b003201dc03a858f02ce0d944f8458f887210ec28c903a82d3123c0b4457f89ae10ec21f859d0a5a1dbc42994ae8acf060c95645618eb60882126c3dd080209321b1c36309af0444516436386c6135c28085250915156603890e52455148603893148917044421c843b1b8a122c6df44d78b0e14dc42789448953100407f934086db1144761436386da0d8c4af8111149216742c6843f0876129c254894513c21b54427883d0a5a05ac0ba89ff080e0e3c84743638b1a044421f843b06c6256c2ce84a7128a24d4427883d0a5a05ac0ba853f1275122e247855886c70d8ca1086d50b1a129c24584a9887e10ec29591a512890d8e3aa858d094e10e421f83630a0e20d442889450917044425489da86c716342538111087e10ec21e8363139a276c1e5859d0c9a2f6c427885b074220f4406848a86c712a42ce83630c9912a608880d3060e232a1b1c43f087610f4427885b107a20ac406852d07420e6c0b581750342105c29f89e6868f08741a3411186c628d42b381110eae100c2548713100112a6490854d14520d8c25485a509ae14840b9890a8a4314842c781b107f1135e2d285210b1e06c408885610ead12a64a68363146a0444a2a855723ee05a426284a90876411a1b1c1110a4210e421f857f0b4617ac0d8858f0a6e20cc1b184d7094a141c282816b0dbe05140aa86bf2b5624ec6ac893486c715fc2d183628bd715fc2d181111242092c4a6836387f60d8c47c45678eb20442254c1110eb212a42c289e8895304443ac8557142e137494185670951158636a84a4895315fc2ca8561022228d43ab86d509c6129446185a5095115fe2a68a288acf16542b0854d0ace168c5144567822214842a68439087e10f42b388370a0e15fc0b595ab0bd62494487817311a117ae290843f087210f42b388370a0a1afc28381450222053c0aa85eb094a1b7c4728d5911d517ae2a688fe8aff14842a684d7124a053c47f45618362248229bc43f087a168c41545218aa62882252c43f08761292286c5c90b2a4d040da872723ee12e428644fb8b2a4a0a1b1c17303ae1eb43b7836289af168c1fc44a99d6e2532088c111140d0fe621f843b07f105a644a84cf210d0446088816911f224842a9848d144105a647c8553144215342548a2902d22532254d3970a9a28a49a9883b131e28d44d8956d0b1a19cca5a88a8891714b40d08416871716344e4411191f204442ab838b128e05a42a68a1a8717230c08884e30916208c8ab894d0a9a0fb41c54111918616a42ab8a1711f2138c0418553091604445108829015212343c78921021e16540678970803b203400e427387c6451c05c81cb018209ca253c439087e4e643649232894b0d3496b448b887210ec041848a89371154229800d21c9044604184390876044424588250f1505a62d2836302d2522a24bc59507c6451c14481ca891b10e421f858f029e2134ab4441f85d21af21fcc34d107e14b21fac5ad0b2a175a1c5c8f9288a28a21b6c5a5036610fc21e8a37107e0d8e21f843b02e614b21afc081070606ba1a9c353056a1d421aec7310b1a34ba1abcd391752515c674434d887a10fc3fd434b87ae354a19ed399128622842b088390c990cee03b8878866b092479480a6862f16b411381e2861f3114a2f4309a7d203da17fced7048642b2178c02902c2059c05c9270858b2e54a928d0a85670f8c0e642b18ea60aca14fc29f05622b440aa8b40856305340a88b96853f2dfc591814f19b50a663328694851b044c7aa40138026278a144c01312e90a06009868c84e7004c4d3427180260b12135c01310b1093600989d48497004c4e74249802612a200ac01300290906009835e8473004c4a4422d80261922114c0131239089e0098914842b004c11641f7802623ea0fac01309f507ce009829e83e3004c34841eb8026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c433d82d929363212301c3e3009117c62f88cb523a620143cf95690aa634aa2f8cab70be2180c65a8d330cfa2fd2301c34f196a33ec5fa83eb23a605c44f545f1956e180c5ce859507c601240e694e70152155c1e5841910121e342f88d248c070d3c3a98b9d081e1c9c2d6859507ea0adc25d88948bcb17945a345ffa60a4a0a2f8c0830d15179668880910aae024455b85e1010634922f0c7592ab9161e95f87632515157e1f0804881230244698452f8b224d9a17dc8992b4a0bec90f401387c6004a17dc55f05f514ae226852b114112ce1c28381184507ae2598eee81af214442d82bb2a35024604891b1196a2adc06b8d110afe474a0d5c2e11335035e69880d72362024206bc09101ae54ac3aa88f303562c6459781eb164e2bd410e83750b0d07ae55b836d15aa54ac5978755019a16e4901840107261394a408b0915ea087486181eb2aae08349ef88e6835716e4a8c952b11e632d43aa8cfb0356312c1be821d0a5d06ae3aa87130135035e55b84e51a6632d42c482d6812334c406b8ab70356162404885e50b4217842f845f986f652b22f8cab701ae06ac04885e50b42162459c84e50b86213c8ab9205292633ba2f5c5a100f917962c48be915c61a5c96a91af29262f7c386870906f60fa48198747205d178e1f48bde8123162406b8ab72962178c2f08ab701ae06ac2f194b10b12347c59c83fb0eb6379c6f484e500fa56c42e191eb10be31d4067884f10a21b5434091570f3e226412a868902d633bc61d918d22ee02041178cd31d664fe49cc8091171e519468b45e3a96216245f48c0107960fbc32f41ab956e16245fa85a1035617861f683cb0cbd06ae2a88ca8820b041439b40d79a62035c9d28bf50b422adc06b81ab16a21624272807d28762c220d5c0d717ea2adc2f091e9072216242f18d0709ca06aa2f1c58909ca50ea2f0c5a1156e01f4642434ba326214206bcab70bc2035c65a8551156d035e06b8b5d07ba2ed45e484030eaa4dac3a594dd17bd035e5e48ae308062ed406b859b2a5e2f7c10e87550e96404a104c4030eaa4ec20a3c2e926f9035e000808129020f5c27289530b12170c1a5885110aa19c43cf88990f1a1f1c0df81c126ce45ac0878145028e052c0558bd50d7e035c3b48d590f722f7c104837d2aa517862f285e30bc2213c8ab94b3196917965e480891801178e2a88cc28bc316242cf8aea86db1d541b645dfa78e473403c933e8a1b4d642ca81b50e4e16ac8fb875725a212e428693b90b050c5e0139489071901262ca933103960124050c407062e028494945db832e3e8a2c7c5b50b1d16f600884fe8b1f1d3437681ea8b0f42b4297c8472169141e1f7914b2725141603c819889ef017c26bc0db091b1e7c24644a58ea646ba247c5892a51123600083d70b220bb40e08133006a1d7221fc2cb087b0e4c9274439874e4d0a1d0c7ab1152518412a86d502d6009a1a6c75926d501d6252949c8003123451a800114420e8403a83d7069a135c03a88ef20fa053c21c4007879241aa000c5490002123c1a6807509ae162c0d8843f087a28a4503859d1056213c2e191d309ca26c429788c2800323e403a84d7101620e44388a290bbe178c26b8075101620e4438848d0bb6000428088050f3e162c9b3889922d61b2c43d88850dc61bd40074001900a1e7c1a6807507ae0004505907d11dd000626b80750b16123c405883909ee20143cf9411015222641eb87310cda45ac37a949d069a17942f180010bbe176c2f083a111fa4d9c8bd89d30d96264c175800707be0a04080820d28e50e861d088f889ef0d3426b807510e228e450783a111fd129626791ca891f12944a6434d869a135c03a858b087e10f40d88bdb0b3a141c247434d891e01d426b858b036214141a6885109ee170a282c50509ad141e252813512a914162ce8135145113de26b8eb709ca230a252c07509ae162c252448f946a123626b859f00ea162c21f843d03622f6a21dc6d11ab110e63d088370a0d0e86246807487370f240bd85a514810d7e2d1927482d3057c0b48802848319cc395415d87960fbc2cf85890cbd04462d984f70b2e06d40f0915d12e2064c1db92d880eb01d4490811109ae23e451485890b3e10e421f843b087a12940ae8bdb0b820e6c42888990e5e36fc6e2848f033a47146d6920f0b1e3624182893482bb09041af85010b12167c21f843d17b616f40a2815d139a0f8421c843b1b7e37140e3848f257d05762c4843f0872167c2e08851106a141442d880d087a2f6c1d091b70a0200042ef815d22860e144d18dbf256a36b2120ca070b1210fc21e859f17b60e6c2e0885111321cbc42d880d074246dc2f185df0bb609048a192af0d95141e21c843f0b0e141a2dec439087e161c4ab864c8b1f16cc21c843b12fe1004ade80a103c608e4026853d2075129e1f4811a86c73d8407c42a3881e1c041514111924201d40888a3506c6129c51f81351421129e2c484a7141e1d54252836d12a9129e09a8a0686c704442538a2d06c6253418388c2894f135c253836312aa15c4428885b1132203422691d3132a46f44dc44a78dea4b54253857f901614ae41c8570894f474c4d844a5887e10f40d985a117b5122e27e818702ae4ce21b1c5a106c50fe63e080e981d203940144363836610f421f858917b50d7e2c684a682d3) (ReplayFast.packedGroup 6 0x152438b87210e3a171414e905720a2214481e86ab0c661e7c3718887111a46a4421887d103e0f3496980551ff20bb48238f6b08ce2d92031c05900c6000c17a85250b7615242a7823b09de55e414e870b0e2e1c8438e85c520ae40f4007902d20a2214435586330f3e130c43d8883243222148e180550dd2411c19c853d1f55130e969914514d5119e8ee846281c3153c11d40638a92130c03180e108cd14d61f783e917c503862c5810507924f540708bf88987018c2338105079215fc2618bc709ca0c3c56d4531978a022c5fc451f87d22c42031d1b100c50386272898880c7000c20f853129ce119c1e4841908ce20143cf9145113214c4001841f04da14942dd875b047611d4234904f00c62064070851e8a63119c2c580030a6a14c442845358a9e55e42e245318f3e4eec8a280a9028a1bd4a4e88951b0e0bac140854f098a548c04c8fb91cf9119e2a785bb0ae208ec3ad805910b620349ea91d316e911965fe8bd90ed62b9a230d04720a211e4240903d008e3aaa1d7c1b70b5e14f4298876103c10e26894869b225d000e2a4800280c71184925921d00c6404c31d8f410ef2419a11dc5bb2af2559a0f5c1eb047611e46b3423ba092121c75441eba07640fc2408ea68007153c00140e1a352210c07083af208a4ad48024003800616ecabc873683cf0f5c4c440038a9e079c90380590e421c5c380800f0a4a1cd419885dd111e1fd4967858902ca07ac2dd957909de3dd47d59057205a068418187a500060e2402f887683d7481c38e8701001e149439a83310bba223440f85af0fbe1c9c29e85350b7655e427785991b96414482385830c66132c23380631e79079e2a780590b761bd400781652af213bc82d8f75053e16640f3871d0e2e1c840f59057205a3eac19c908483d74a2422a853d24261db20f3cdcb0e4e2254a4e92a3099614e202cc54900b21d0c39a85bb0a4a1bd49ea800f0a9e13bcabc8fab20b61c5c38e872120ae414481686ab0c661b8c447888d0f8a207c790863f20164774823416780e646e202cc54f0e8601649ea816702d616ec45e853d03ce13bcabc8763208e3aac81e85c508f6213c55689bb14ed079e09c93d50b62361c2078d9f031e06340f387210476056c02781e9150e293c5418a8d0fd20e720b3c54f0b76059c1f184ef15e214f40e392fd0ed2499202cc54900b1059e1f181ca812716844fd40598e8601642a793d507c616ec29e809309de071c3b481cb15e2499497e409380b21d0c2a793d50dea16ec2928139117a024c35384ef2af201e482d87170e4207aa049c1390a7a153c9ea85bb01260acc2778af125fa46e4845846502cd024e45e93d50dea16ec2928d87031e1c5c39088f309ca13bc0f54075982615445d940598e864f5437a85b107c616ec2a784ef00b2071c06086ed00ea11bc932809305b62672376c6ed0a8901663a186f50a9e16c42dd84ef2af21d8c3c7800f1f561ccc755903d0e2e1c74390803300b2415c828902d090e093c3ae478fa59a11bc03592ef0a8911961c7878e80ab11e4ae88465282e3dd402a92c51d5507ae16d884883cf07ac0f3478f88121c041f181b51ec204c4847826303220624014478b98261e063b58c0a8eff226c1b7477d91321df23a1c7431576110c3a18aae883f0e3c20f477d94f64e64539433d94c22afc5518151157e0cf4551436f85d20dba3bdc3ef0a050a76a35829c86531c5c39083288e0b1c1438683288eef54d449b47758056561a3b6cef70d5a3694886476981721da23b5c15106791da606081928ecb15b40534761899a15123aec1a30ef91d2e1e289288d4f02e435344fd87c615ac27e82b3039603040b3421f80e25582004d15328c2455c2e3851f2b4a45c4355860f043e00223a3cd0f2732333a3a1c4e50b761cde3ad8733ab3e416a395c3cb13111b3e2d9848b06c607d438886ce8e37024c909806b03c11c461d991750eed1bfe10e83408ddb15ac0e546eb851e0a4c30d934a8d1725fc1b18b25162a16cc126868b168915961bb85648da7122c7b081f503d703e40c681930eee07aa367c1eb03250d8e24583628d9716843ba88dc8d83067c7c54039808600e235ec22f23191a9e06080288d2b0e3c80046919432518200ec85110b60aec00e468daaee22aa1a1c58d1a55088e11183428d1711048c893988cfb09549e086ab0c720354099860d0c59197e3cf91508cbb15a4a5e46578ce632121fac3f50b5a103cacc874e840308045a345e58b1a5692100c5e50402104433d9495190917c60b8846a8593066415081392515094e36588810c3108062f2865d012217c42528ab70592094c1e58b9d040210642c88d3317ea30741dd83ad100a0abc670937d071e33ea164c253036a0802129c3ef07da3002100c2610796106440188051012455c8a988990f8e28946998bf527820abc07b82550d021a143418cfb019e034406a816d080a07641648ce11896086c1c0808104a6094434d8201243e18d432b45e387da178a32ed1b10be109ce2ca8272802f54fc81340018002005a32bc0010e65194600086c08c93000495942238002088a31bc0010ec9002e000800a8c6b00043b6400980020022318c001105918b600088308c53000495845e78002179a30cc001105d1846000885c8c1b00043b4460b80024a02302c263044d17c62f284110122)) (q (ReplayFast.packedGroup 6 0x326a360c3fb09d2006a31fceb7178a168436095b318b60f6c2eec2d12add15ee2c4857b00123adc2ee813517f1177600481350af63adc85883af02d60ff41c886fb211e17722bdc589061d119664a936716e90b4e2228f7e80b7167c2e1884f22ae16bc9f591eb04aa15ec02d400988ca0024169854f0b1218fc367945323da214444c869d2b490b4e004846505a6153c36087330cbf16242d0865f0b811cce26f8bee8a8306842a0472b86f61bb61c28c2c8d33137c5ca46158a9e1a621cdc3f307350d4e2068352873b0e041ce415987c60562190c3210ee914d61f685348ab3000c100449189221562104c3d904110a36035828c84d71014135403d8c2a00f21d2c3730749109e1e484268dc70fb452046cf89be34a2360c4df19591a6626f8b3e8d170fac1f68bc48ca3000c549402f8b1200ba31fc3eb07de32e2309c5a124411196004854f09be342a211c14d2aa10b5e667876b1a1d006ea0191ed019e1192004c01b0a4a184c16b84230b12002431f868b0b123b4c8f786390b42170c4279157240a214444c85250a9226b465995a52abe198c36286ab0ca2547a345c5890b42170c42d880d22e20e1460b463f8b122f341f7859f0796170c42d880d082e0e145d64009963a2b6c1f7859f23de29f42e1884f10a2216c8ab8899101a075c02f80088847329416bc58905ae108c16b861300361a2c5fc42d785ae15249cd42d785ae3454309c63f0c2616841f686990b12170c427885b22ae20340eb816b162a51442818c9b0a7e325234cc6130c7e1624345c5a10b86197ea31885a8c2718fc00d8613178918fe6528589003618fc5f383f70b42170c427885122ae22640eb816b0a7e15243a3463f8b1218fc2d085c3109e455c322cb35240a33aa31fc01b17cd18ee27495428bbb152407c401b80361774077933d0c7616241838b151972326c2cf9419228518ee2ee8613a3a61f7440545dd994a006c183858905ae34521b1c3df06c5094e35582528b33053c668448b8326078a1fcc3c724450b4e183801a816b16cc24582d3017602d4074819303c10c2e364837705c2054418542d38b66122c2b883f9032603a4169457f89d23b2a2b8c3e102b6071a211c5890e550cf63438a9885a745741d9876512e1006e2a7801b0b7613bcabc901a805f0f2c08d401b85a6000e2a48003005e10fc2118003005e0ffc16582610036162419e859f0ae2170442788512ab61df22b8d1b1005d0d8e44c83628a8b021c3cc44658d02550a211c13500050bfe17f90d6805f00bc0704363a6fe197a017c54f005d0c3e3438c2e805f006c0018589005e04d41ed8099061e55bc01c80450e3a37fa017c549005d0c3e5448a811522137c16b402f8a9e00bc067801b06c61624001842b026a2aec187859f0b82213c8ab915301ee108c9c98a70884702649fa93c70a8900be2a7801b000604d41b1842308560f6c04c8037061e15c437d871d08c649f48ee827d08ca39ec01745718072151638e8462861f2a245468a4f14c6137c18743638a92000c00d8589085604d42b8857f0006006c2c4842b026a0d8c19e854f0b3e15122bfc0030036162421585af026a1a942b8d4a90a9e15162dd80992af213bc38e85c11d5640b4828884f049e454c5409393152114c63608fd889fb3acc81c82432025136e33286450d31130e200805c88cf0354068860c84e30b2c3d7822f04e1119601c92e9211e229c936930c88c3186ca46445f8b621f7a1d7cb4b17f2559467f42f1913641c2085c613021505660ac86a681f303e46974239a83a0a5207ccce50ed62d2a02ec5af03c6061c07c401b8b76153c277801b00b9043e515810f048a560a087cffb047a4032084ceb31e3a042482d401b80061c848f4801a80eb068c741401b8006153c390871d0036026409a85bb09de55e49bd80748037153c00195790b8a21543c685490b76006c2cc84ef006e1c7439087170e160bc406780f50a4a043c11c902d20ae41441d7824f08c2182422f9046879b45ac5d042f192fe000a03ac4e500e90a762f48784851f17b42fa866080eb162403a419183721ea201cd1ad278e4e0c8e693cd298d006e070800300720e4c2a4843f026a16ec7b086cf0a9e1c742779579053a02648168eab20a240f42e2824f090e213c6238baf0036303a03ac5310d963042031c2950c4e0a3a01cc0e1000600e439091e880b308bc0c892c88073152403184e5000601646598589036a0f6c2d783cd2ade1bec1c882f109fa01d42d085c310aa1e3401c871d08c649f48ee802b04fa00bc2a243cd80c6139400180591966162417885a10b8621543c6872100ea0f6c01c871d08c6548493e403980fe00e44be43398e161512178cbc30ed62b6a03ac0750f022ba2031c4e5000604d402c85890d96018a11dc02b07b609f498940638b120b5c232405980060f6c2d9840103c645d43b481872b7a0bc4027805904c2136a02cc003080216cc0f187692b7a0f6c8ba818705e2013c021824d0b1245749fa813500c610ac9e38857067213943c5842b10ae01643b5823a8673000c09a868b15f108ee16b8c2680b3139402c406387b61c8421640598856215c16b8c528007018c55780030b761394399400397e24f5400140558c9a468ca2f400380c62abc2dd875b0a9e13942dd84ef0dea003c39a806300060bd402c826d0a4a) (ReplayFast.packedGroup 6 0x213c8a9935710a222643cf863f170e50448bd9431088202a4636866d13ba326a31fc00909f2190c15f88511132213c8a981b7088211341c8863f07b2051c5b781d916e918fe44c844d0f3e18fc8f484648c87080475b8d11004646c465a44f98b1213e432182950ca2110c5f34651852a0afc427915308822f144288899089a2efc1f19357091e2f72321c0090c86110c6884643801213e45fa83fb0c86559467d464384020f740ef8391190a195c9df8c4b07aa113465a86870fc513e62c4864309f20a5415f884f10a2454c3cf889926ae1b3c8bd8bdd0be62efa321c58900122e745fa85411a220f5c32183bf0d0e195c1cf8cb489eb4d5c0ba84f48c9b016c627464591561dbc8bf45dd80261d1a270c4e1171513e65d0829516b50cd628e8a2f29e214fa0e9c3d926d5060e17085dc81cb14dc19a80e503a6159c0c183a90176092411384f8877b1b249f241cf87be06dc203838f05d24e3c31183272a6e54d419081cf077914161bb8706857f16742e0416387c602fc0b140ed881e06dc39382612a2a0b3407691772396141415f463b836e01a41c781dd29c118a638988cc8287050c124461582ea05cc53a4163a54622543d38163038d17761f885dc8c270f6c9b7460591321e7ca2641dd8e4e0f7c9e2826308120ba40db9537041a082c0ee8227293a1dfc8e545f987b60b443aa95548a2b0e0403343bd8c0a14520d4c38506f630c2009c407002500b6203838f05d254d41ef81b72a6e073c8478185031605ac8eb8081035205149c783250da20ef4105802d278917ce1ef8147871e051a2eec37d0dfd172e0ba805a89eb1b7c42044e789ce06ba11dc3dd2ade4dac1c881b505d208ec47844e7835a05140b584a889bf0f74ab7448f859655ba205c00904010b5e20080bf269a56f42b49175239e078a094c2cf01da04a20efc3dd0bb904a6203915d03be15a429b8335030a0924431812500860722047c0eb011e04a2160c0eb0d810a561fd8a0881c30fdc50440098c7600245a58009003601962218b34801300249ea801b0b761d6c070800927aa102c16b800909ce0194160810707960a542c4859f091e0deca948c6c891f105c401880522ae226422687368583139c08382c1091e3222160c05909ea139c083858905820c561c28381183d0b062cf811a852b041c5fc8cff04d716842fc41898702137a083c3ef07da2fe202cc6fb080a06d41f0838f04d60ba4175869500b209a4083818903e653dc98e8029064e099c19040658012102c273806525e61a3c2bd40658012102c16b801b04c202fc1f182cd052a19b42dd875b0b96098405f83e3059a0a542bd86650be6019401581b5080a1bec8bb83c105820d1c18a857d0e4a153c99045cb89a61cac9fd451b86f630b227ac3c7078a3192269c3e907da2f72257c3ed0bf10b5e00d82d7000631c4557800900fa4f542cf8d1485af006c00484af0012006c20585a105ae19148ab884f0c9a146a16bc58905ae31c422688990c250b5e0da81d9068e0b5a257c4e717cd11a62c4956519d5102e27a840b08d2000c5b78009095e46c45ad44af8b42134c40588390c9a15245cd4469881613d400485412362162c0018a79177e1dcc1f783e917f255145ee440b801213d430a840b01da4cf4a6a818d0b962e1c1bd84af16de106c23488048b97002430a84f50b9603b499e86290ca20fa49ea8cfe8ca3162c9ea9529191118a620580ed29aa063499e84ae8c2b13d400485cb0c2a4f545d046158a824f545fc45418792162c2d083ed0b82046c2a08eba8b97110c27ac01b1716002427a859f0b9512be16684ae8b97015428dc5491a1d13d69ea8d1489c34d9c66744df86f63322257c26110e511a644c844c821b07ec339907e8037006c09a8b4b0b3e04340018a5b089701f4582410d8036185400d800909ce2b842c481351696167ca1d95b31609016e040837d0359006e00491b1003604d4086800315762fe42f58c8880370434001859f00362efc03e8a788037043400d858909ca0fec0d9859f000614942dd91eb10be024c02d85c30d021a1434180cf08ba11a442888550de6209c25795651d761fec0b686af0dd2221c27a807d131631ec314844b09c1006e2c483fb09be137400d957889bf172c328410d80120ffc1678135021a2fe426f851a8ba71c842df451b826a2e842c485a10b821684427885122ae1e7c90293f919fe174c672410d801204341ff82cf09bf16fc39091aa821b04345ad859f00aa15245f9410d80120ffc16780f10b121d0c26f86131132190c340851b021a31ec8bd86988e871d0c2c4859f0b8650ec427885122ae2264902873722f62e1a3a1c5890b3e0e449a7884f0b811cde5df920518d91cce5359367153d1b3e5ad936717a518fe31f8b6e8d970b7c0fc8f448d83023c096463ba7aa00222d7c3ef02bd15ee1f180bf059a462433a83e304c202fc031406584c201921a3c3e304c202fc166946500ca4e048c4410d81e218ea07cc17107e6108a04ac37d068d002607c80090d8215ec07c8a990006025462d40f98b1216bc2bd80090d9e0c3c09a8abb09ca1b2c5fc84010d4a093406780f900ba043405485708d9f15ec0018009026a0c3c55d8c8929022e8231fd36718c90426ac981088af71624004857b0c7e1b0609a8cb88c7f00242bd8b151d6e2f1436095650c7e))) (q (q (ReplayFast.packedGroup 6 0x20344b04017869e019c570801711e62cb43a98b15294e2bca00fc753019a35042ca801e802f019c5708753002d019e1e58b2d07d21064017c80322ae4e1c017405b96962cd402d8b49044a200c8a98067165a4d5c2a6820080cf0894401915300ce2b849fa91b1168e55b458a40678662296c112880322a6455c1e588f50366169c8ad825528c24f0406a80d10c721a0c033858d26da1b14112880326da1aac31687950fb620ac293813702fd016e59a805b07de2d2441d8b052a521634033c5531689016e5a5805b00ce2cd41f783cb169223d45698a5b03621644a408b05044a4db44e48803100a19c433791530fa61e7c0df81c10156025457081b7014a2c548398b470b46452439e86390d5607643188b250ece4f22052c4070d0e55b439c8b470daa063c99e8547019e2d14153945704360dbc59240958796164411288050f3e070405580ad037e200c8a9915707de2724337867126da169c348867d22b5019e59a83ef07962d2456985912a522c140338ae126a64fd458a8b470b46141a033c3cb0b4e141c58a87bf1006258202dcb49166a2d2c59682251006454c9ab802f8a9a2d1a00fc5b9081e1c9c44a84cb056d004e00f80550b76002404880130b120afc429885b0f3620340729143155e172c61b401f803e004c016800900aa016c01783e10e4e103c2dc8163254645d444a87d50f4e24cc4938229014a0334382949c805f019c2ce80e909a602541bd802e812b2f742c48a0880cf33ec6888bf50bc60f2c135405b80b6162402a8013057e213c42d9157101a019c0948175057e216c406885111321e7c42787e70202007c17a802d0012450c5c58a032b5e5044176943122d6052c30782650ce619bc0768ca5012a30da094c01300aa016c2c482bf10b62034072cceb0dda106a033c0e904e2171c8a18bdc80b701540168009173a0c1c0ea4055803e0824016401f80120154100859d0026016c00f8cc9199e16241e580e4803f0804033817506ee007c3a5880b1072085200fc2010b12007c55782bf10a61e6c9e785551a15019e6758aa70312019a02dc05b005a0db400480550402004c016819704e208ec3aa812906ee18a47ec412997ba2a9c2c489f7274a326a02dc055002600242dd80910b120afc428879f0e66162415f88530f3604a4664817500b6307a094c589057e214c3cd8729170e05d402d8b6881cb0624253405580aa0c1c0164055802600240cb802d01ca08ec138805501d2134c0c4812884e305d40b98bdc8477332445d8bd2825316741e28589023503a62348be681cb33ec5fa8ce107a205c41bb85a10dc6344402ac7551f6d007e6888ccf11ae343a009c009005a04a400f801301ca08042c482bf10a2216c44c880d00aa01a4ad2867304e10156094801f002616240048055005a039410082bf10a22264034826481cb4a8c29b8895030a0924070c57101d1004e02a801f0252002407080130b120afc428885b1132203407287468027085442d880d0026039618a841a80270854428889900260992070c20119c203943b58d2a803f0384174812907c200b400486f70a7e28bc1c78079032a49bc00f94f70d9a07da10ac589057d03862c48009005a04a410a8575057e214442d8899101a11340708bd317ce2efc46b91d304762fcc1a38bc481c30afc4279157005a524c07042158aea34445fa8ce10b120f2c1f685a10702046a0eec1dd170205445cd41dd829a053c66f41d59a2215045fa4129805a002402a812903aa2e2c2c482bf10b62034a3e8b6883ab1624004802d00aa04a415f81d5042a214444c81dd04ca214444c885b101a45ec138d47d180909962268c7083bb0ba40ee83df0c0908562c48009005a015409482bf10a21e7c9b3885b101a333c8e9949308c907562c48009005a015409482bf10a21e7c9b38899109e455c0ea94310ce6051c1ef8bbf291631c2070d48b01c232920eacccf29161b3a094c5891a222e742a08bf50252338437b949d00d23214a9483eb0d2e32d2034c38f05d206dc31d806904ca54d436682148253344460e83eb292632d202ad487005b00240948d33005a34542ce94af10b62034a3e8c4e805b00240948d33005a33fc0ba8589057e0ebc428885311321e6c2268c8900aa0b5c3268aba80ab162415f88511132113464488530f361e7c42787e702ea16745188ba1079a01541769411286214140a580a90cda19c433789dd189e32e42e58095812a1b6c3708386805b00240948d330b120afc42888530f3e22643cd844d191207545fc827103be2aec627802d0102139c672427197420f3417693670d7e05146ac8ce483ab0f6c2c482bf10a22264427915702e6511407081d5072e32e40678731059619b48c982bd04e22e8211dc6d90702019c53c41298b1213e40048643057e213c8a9935709c204a432882bf109e454c4288899088206dc226844318e232940ec85dc8253002427c8643057e213c8a99357025211048d88c9a8253138427c80090c860afc429879b10a22264427915308821134094848f047618fa247c44d091e18fe8d88c5a891f0f742478c951532304404084e78706139a094c1df0252316a270c00909f2190c15f884f22a64d5c428863f09c219462218cea89c322643cf81b7088211342218b8b09c2329463882e922ee0f7c01586048c7f002427c8643057e) (ReplayFast.packedGroup 6 0xd5401180130b1208ec59a83ed2a522c12011c20900464d7c1aa82bf04760bd418483ff0726004c5a582f905d24d0c427894505ed08ee0098ae080470d54009820900122b840ea83d904760ea45848ac72b12008c57f43a98ce60efa11fc01300120be411f43a580560c9a156c26903e50586156816087471874a6d4075834201d21d0caff26ae2c32137c26f16790e6e1e9858b037d0dbe2728a5a86ab0bd48d8830886a708a40e343518bda17a4381430980d20c2400982090b120c3c5a5430980d2006c0098b350cbe2b82047c4e9011d0be6596958916950bde0098b44857f002411fc013168d07de56194ba831f16244fb8aae81b719cc1ea818e80bf162c1fb85a11d76500c2e0805f01b6214444c917b0919008e0a383a08037008c00d81f71d6e32920fbc01b047e006c0fb82090036008c58982bf152e13942e288550f1a2254067844718190afe0168b128037006c0098b2481671a0405942ad8a6206940d18f68854710042df41619d3a3b8c0d08e8e8037006c1048023050d022e1c781608037022c011801b050f004c59a401b8726004c569801b080216fc1ec85b70d4a078c8ba80f5045256f4ae78a5d23cd09d62268a648117022c011802d1d6e2cd2137d357165509262268b00811700b40ea858b0116296a123c6190c621fe42588bda84871b440e7423f80262c3a011c02300d107de0168b1480d3004c58a402380d20c1c01181d580262d2a0e1c529209d024636f914880d3004c52d801309ca02445878443163a070c57d855900d2147c90041c388862c742c4952900fa09041f4859d06e22c44151820081230fac27285bb0012480404841618dee09220a5c3ed02871644a94410f84b219cc08782f704de4c7a087d3b505f21cb413a406f80de3132052c2fb100901be0a1806f05a2321a037cce3028601bc1668c8680df005c087806f1a260f141aa8803014a0d6caa38cb719fa0afc69a40a59a260f14052414380de09b433d94d902960b3c0a18ce304da536433d81fb02c20e0c00b41439e924ccc0be933b0856050a0b0d09f085642220a5c26d29b219ec00b875b021e442c1ca814b213e07ec671414ba68e4cec7a48f9d22723c140cf82471fda0d4486440df81d60752037c30700de1d5406f414386de050c122824f1d91050e86282431df9037e0be806f802e043c06f806f059a19eca6c8723206101be03780df2986005c087811d0e4e0b5462680bf050e02f413f814323b2192c00c8079046a058424e871f0afa15e49d34143847e215a06fc017021e01bc08e872701be0b3433d94d924f6374c626841320620e5416681150e4e0ab415a822f06a64ca42b983e50386050a06fc11d05aa0a1c13f8283189a104c06f927d0afa0e5206fcdcf092a3512037c01700de043c1cd80df059a536481840df8736052c03782d503ee476432594ef001a08d406f94ed0dee0da41d4947683ef0b541cd814b00de0c2420486f70dfa4c2c1b383a9052e18840fb4309802e338c5fb8d13196e0c2467e439b829608fe1ca871f27c1052e11f80170296043c166806f206240bc626839b23ba1a8481681231ad613a4693439ba05e118c09186a120590dbe8848ee1048e42ca0a5c2d529b2052a087c10f06de30f2142c07b032901be037823f872a1c849f0406f820219ec1668285002e0a74626810f00de4c8430d84750cea199438e851d0a7608d435d81971f8e3f5c7888fbb047e3a4c08c84991e664b0c7e8406f8cf60a740378c4c821f0e0c1c28cd480df0b34142810f23be01bc93e410f850a043a1cbc13924910e1e8d98a0085871e9c33f41f181e207c4161436f87023092052cd3517ee029465b4355882a488c1f78cc4868f169caa0434186f60ada184c17107490bbe0fd8c3285af20144b042c181d600a215fc7e70fa6454c3439393043a1e242cd82a70746033c1a0816b03c10ade1f794d684d71024ac6426785021d42132c4e90581092620491d7211e53c43a841ef8d6e4e1a073c26301cd07b60f681ef0fed08ee1eb83d5158d086e1e883d71595085650080ef15e24c1498a92fc83ab11cc92f401f869e007a0c7c6870c5505fe0cb8fce82c716cc245415585a2184a0a5d1af27aa4b54386832f0dee19ec35d81ff1fa904de562837f159504ae09583790f6504ae576837f163d04a62ab928e82130eac13394be81db0f84a37815704920732074c0cf13e903968b1939c818b13ac077812a814b169c2834067959e2cdc0aa8b20802f2d2400b80670cf61d6404ad4791609019e3ac8067012a2b841ed840115e64d6c58a84312b5651540528b4b0d0e419c44d9013043a4dac59640a595e647dc3ab889b06aa404c10e8b2c812b1d6452d809500b64d6c0528b4a812b296c569809516960e7c052c9bf162902560e88a5b23ee4d6c58a80d91e820314262810880cf112441d82d116962b4c0338b15012a3adc5704095a78622a445784eb0f3e1ec4184941080cf20ec569844916964d4c1cf8ae080b71d5c2d591f70e4e06d42ca850d25a212e49f3402fa8ea218200bcb49166a016c00b834f005e0c1c570402f965a0fa40178b052a5211ac2c6817b168a15245a3402f965a0f2c41d8ad30b22019c398866d012a2c5401791d2812b20ec5698b2d059a10342d5875327ae1d345a386d5270e0e6c17787ab06e20ee459240679146)) (q (ReplayFast.packedGroup 6 0x2c12049c79f27f2296a02fc01b003a015602980cf0815014e03480b10ab1007600d801d00a616242cf85c110a2226402a8013001214ac5634055801209d2029c39123d201a200ec009000629bc00e85590a562dca00ec3910012000c53780690b3a47a41f2401b8036167c029858b0b8200742c5859f0b8221443cf93f9113200241e8806914b2015c1df916b0ab21b1c04f91b10155014e00d80530b12024a029c01b01ee00242cf83d1019a14042c48acf077e170442888990e5e1b1c361805f0402014c9fa8b588037054c06e80d70ab2080402a93f5020a006a06bc0030e5221c406b8b3c81bb000c5308ab101ba1ca41dc41538012000c5378b930a2a2b6209bca590e96295a02fc00900d246c402f40f7801216240498a6881bb000c530854114fd033e001859d0e5229849f78b0c81630b2c1ed834b10e1024e1e2800901620e0409b407d801201a48d8800324f22d8202ac00900062e4c5588c7927de01a400191b117d90026001802d0011014e2cf85c1109e454c8ab81b307f603dc12a93c128c207b4068816d0c72198c123400981ba0404034805300aa014c00481530b3e0374080800309ca162403e85c310a20eac44c820127321524583405380120374080855902a613942cf840f0b86213c8a99357165900260a9802301ba103c004818f1649002620781530b3e0374080836f0b86214444c81c104920e440d3815301ba01a400491b115c10026207859f02020dbc2e1884f22a6002403485bb07f6024c9e08053019e1a0411782310aaa0c3a0e0c06904c2103c0a9859f01ba04041b785c3109e101414382cb0722556c1518ae0834f03740808023019a2c9202ad1b100a902268d88069811201a20c7c59f07de2632044c003005a0374044800303a905ee0018ba082a7000c5a5401b8006006a055cadf0e522f4200dc02d15cd000ea72801301560c24034865f0002000c055801b17ce01a4001818e82930fa41e740ab8002004c205859d0292112c05540cd8012033410040ab829202ac009858914a20904a94837307d6295ca498a52829302ac2ac80130b1216741b785c310b62034224841a819b0f3417b40ab80060a1a02bcb0127de2b3a001d3a5000501560118afd14aa17ac56e400380aa072475b81c906da015c00182010b3a072400d82f50b72100c2c480cd09ca1d5448195190daa086c2c786071aa619bc58a82f5043616742e1884f10a21f9c0558ac502f62b32055c8990e5e1b0c3cf82bb2a4e07040a9814905fa02ac1118b2c819b072400d82f50b72015c1ed84030e4e294c526821b03621d544819519019a295c52786d50d020b8410e8375034e266a0e4c0570002000c100859d03922b6c529858909ca170c427875522ae4e1c9f08b10839303742a88ae081bb000452d405780ae0db402b80dd15922beca408eb714a5037602b8eb7160a015c00d802304361624339844d04b2225c06e924d09ca01f41d485630b3a1a049aa8ad50bfa1c0456640dd949a06c49aa952b14ad015e3aa84030b1e181c9f08135004607bc02b8afd15ba2c9c0e48b1e80af4ebc3408ae1160a0f441fb85a10366100c12c8673089a015c3f18897113e1f4ca8593550ee20a9406e822b0d4507be56d8b1116322bec0e4c1ef089906ae1358a54834f1fb43e587d704ae0a9c06781a682f70dd40d5411ba4f64d1c0e4406780ce166404ac14d02a22e32032c5690399017e2ce85c110b6203439482950ef62d62000c2bf000201940098023164a0f345a2875500be2b4c217867b0129017e009800100ca017c9d28b1480bf004c47a84650202017a000c2bf0046004c59280131696019408d82cf00020f74218956f02f500060328465002604045698001073e2c1208dc0131696004c2328b15081e019408d8ad3047e077c06d8b0482371194009840f020223d434393c301b64504454817909ae046a0bdc37108ca004c5a5899f165901960098b350046004c592801308ce119403285a1078a0afc0bd94931659119e00984650cbe2c52032c0131696004c032446580262b8475b801315c246c40098b3500260c2415f8013081e0f142ce8b1507d647f2224c37f15e50c26184801b15b90ebe10e83ae879f0f3c428916110b50b0607382c0875f1b7c1d7444787d60a92221c5a309e911062c693a286df0dbc00b443989d654421dec58d077910c61ee93be868f16841a3440f8b12005a1cdc069192d0c2617a830881cf02dc073422387e2088a185c3d106150ad68ab81b307f603dc15a87f6861f13bc4d0411b87f6500a058c59f07de046a000c5a10b161704187884f22ae0954428879f0b160f4c1cd94d1016204cc8ab81b307f607b4000417b86e605ea204d1b115310f9603e8b7283cf13942c581e6879b28ec4a243b9a7ea08021d7c68d26ad0eae427885122a6226422683a0874b0e949cf43a987aa21d21aad1b100350cd63aa8334828f10e40a342f9a9e628ba000c255000203da15ac46704bd05ee0bd86e28047008c17a830904d60b34a9c802305ea0c24135939500260d5411f8ae084d7008c17a83090b7610fc17c81d92a7215e46f3875b145e0ad413542f9804615642ce801306aa0dbc2c485c3109e455c5709387165908ee0cb8fb6813f06cc2e0884f22ae21441fd91ed236e03dc12a86690cc618e436b85270c622f6c04f84b08047) (q (ReplayFast.packedGroup 6 0x1f402941c790ae476493e41999ede3a940c8ca4b27fd062e2a68ab682b30e841c181ee8273127474881a51ec903fe60d8c3928ae2d9207ec673191103d63398b6e816319cc5df40659b1635140cf8da0809f1d540014015880250e400a8787027100560278015002e10042d981e3049a4fd412583dd0ed2071c0a28eb709ce07bc1be86d301610176113842b203d013e00a897f009e03fc261404f809e005400b85b3080245d44bf93f50496017409c815900ca147433d822701ea08a407e8163894e15941cd415988560882032c0150b66093412591b1089101760808015080216cc0f1824b0ed20174acf8e7c80bb013c00a80170b6609349fa824b0596129c22485650da60e6a027c101002a25fc20085b303c6092c14d80f500ba03fc0328159009e04e41108233012610ac38e81e882730a8c390875e81ff010c02095bc80cb019412580e38a3a52ea032c10101c5005675b818b2b521f54032819907ba16dc1508015038d01960c5840107ba03fc3d380c100ca078a07fceb7002e46c40c5824b01fe177cad487d50272139c272950d03dd04e61ee8159027200542b0806482b3092c0b195bc81ff100479783dd0802062c07f80b91d6e005c8d8824b089e0a24039934102c61a9c0ac858509ce13940c8846907e2095c1858393074106660c58eb708020f743d3933f0cba078a07fc1cd01fe15a48ba418b88023cbc0c2818b112606140c5801704960664ade86a7251a0e4428e867b044f40c475781a51ef106661c8824b1d6e062c04992c700a6005c040807d1d4a0e0c06940ff838e07348e780fe802b1004352801503c5058e05c84010182058c9a084a90ad2089c8ba8199032209fc3af82a302021c7c8e68a4b200e024a0c8c40107ba06d40c886a503c604fc00a83c10ade4d020c8c40107ba15a42bb81912681158620092b70d4d156620382271e5d0606170814d0301154602a91430035116e028845a85ff1c7417f454183820874245453187964e2a1bcc05506f2024a295c38507060df40d5835503a611aa294c3b329f20522000c00129d501be000806e802f000400b435780020d5a293c0010d75088600082208a3f0004a7e451d800253620ffc00103fd0976000825c8a2b0004a624513800252da286c0011a0914160008ae489f300044cb44f580022c2a273c001155513960008a9a89c3000463044d780022f2a269c0011635132e0008d36894f000464f449580022e22247c0011995122e0008cf088d70004684446980022af2233c00117f511960008b4c889b0004681444b80023462224c001197911060008c8e886300045d3440f800234c2205c0011a39100e0008d3a87cb00045af43cf80022f821e6c00117ad0f160008bea877f000459d43b9800234321d5c00113ad0ea60008c6887430004550437580022ca21b7c00119cd0db60008cd486ab0004674434b80022d3a187c00116610c260008b52860b000456b42f780022a52177c00117810afe0008c868577000463b42a780023232152c00112f50a560008af6850f0004612427b8002305213ac001181109be0008bb684d700046194249800230f2123c001172108fe0008ba8846f00045cc423180022e0a115c0011749088e0008a6c8437000462b421980023142102c00116d907be0008a8e83cf000452f41d580022de20e4c001198107060008caa8357000469041a78002324a0c7c0011a4d05f60008cae82f7000463f416d972a34a468589b319b105a61e487f282bb1fa41be8aa482a710349974149874e3e02081c07108e500c60008ea5205e36ec6de84891ad6121c81690290062052444492a11e7612dc94295c10a264714a1f92bf26ea1d8c7f990351e2e01bc7b7849d060a040c52a40319d4a40bc244902d1ad600c42608f3a8063118c8048ea5205e121c8148489205a35ac0a980310f79054e91e84bf206500c66dd8dbd108647147f9803102a6203c818826d23925034312827b0cf2144c00686670431054e6dd8dbd006208144078f1704da048495e804d046d0526752902f091235ac260902c826f1654a37410580022e7a07bc00117ed03760008c6f0dbe323a06bc00117fe300cab68bca81a7000467140cf8a0e316a066c0010ac102c60008aa11556110455e40ab8b1a54a204fc00103f6536433d8ffc81270004626408987de05a203ec00101a501a63398c8280bf4cb40f183a72979015e0008d3480ab000467e405380022ae2004c001001100b63398c708047000465b401d800234b200dc0011a25004e2d28a2280130bbc637400382fa000601180010012000c02b801b29023192004c00300a6004a001c01b0012000c00e40138036017c02a80130059017e0048003003601a45518b8519ae04148d88bd880af006c54f405580360024533815d16f9004e00981e7164100b600d81ab153a15041aa8a72803b00b4565401b8002006c00e859f00aa162c2e0884f10a2454c3cf93f900ae014c15f800326ae0e849f88a5680af167c2c585c110a21e7c9fc885b101a213c8a98009000604dc15d85ef00ae09bc2ac4055857e006c00e85890b3e1704427915300124d5c566829501122d5a00ec01d00aa00240bd401d8036007420580030e5221c459981491679007600483d100062e4c2c4807c8037006c00e858b00be167c2e088510f3e4fe4029809327de) (ReplayFast.packedGroup 6 0x153406784eb107600c416682d10bd249b407587212506037c98240eb8aae1534275818723ba11cca84836b01d61c2c2ff41878aa6155c27585a924be135400b85d7023203ac38e91df08c611140f5824a81df00bc048834f0aae154c2a684eb0b5200c416680ef0bd249b424d845524be003415c85d723be1c849ee40ef8aae154c22940cf812200bc1ef82e90aa6155c1c79535019e116494b80510fb1033e04884eb005e0ba41c7953502de155c2a983df0b5220ec01882cd05a2033c2e8870b0e2e0ca401b83270c460514a0a80ef0cd6502413e8321258a160c1f38127099207ac16240cf802e0e3c2ab85530a9a13ac9418039019e05f497e81eb1136118c61f417d8c9e4c54a84866b02c1033e01c8017071e0ba4982925f01d64774239865306d6118c15c8b69019e31220b7c5570b521c7433080b7281505a67d781691d5d0196716806482d3067c7bc41319f5a067c7bb41298d421a6c82a40ef8cd60b3405e8115241203bc1b5411da56a0cb4312845a81df47748b640dd9d0a3a242418e8a81230b44017806f071e024404980dd145e1d6c27e40dd812201bc1ef802f059a037405f8283038d0376017806f071e024417483df01ba0c9c38c927c81bb0b4401782cd012201bc1c780ef09d200dc1ef827d01ba4c3c0da832302620d64ae640dda3ba0e3c07784e9238a4c3c0f58237077203740be40ef824e436c178875b20723acc127905e812301bc01782cd05a2048c08c80170126042c1c78a2f0eb640e4809852b070a091411e81c120be401434384ab2656419a01cc11925fa1484982402f85a2005c021802f012200e402a8ceb1076151c2a58b8719f233cc1e48544807300bc04882cd00720b4400b804301de008c10e90090e42404a077c54d005d02462a68092805f0b4400b804300620b340cb802f01de20ec2759475023a02445b48bb102d2312a08eccfb170e05a45ee40ef81ee103c1e587f2812300c40cb802f059a0b4441d80170186065c0218fa1012208745e28b75196a053c3e640c384e205c45fa40919f4208742a98cb2805f005c01882cd05a2006c61b8ca519d62f9c2758171005d00c6168835b002e00c4021c043070a0df467540438a3630da018c043018628041ad87a701de047427583070b6e04a410a80910bae1c7439080308253155c02140ef89d603bc0948a0081871534021d43907660e9c1d882cd06b628049d680ef060e16dc07382d100de1d6c126853d031a061c0c9816f04160a5c3ec82990cea010c049861b0185093618382d106b607fc500816b059a024c02b8023081e0ebc02a41298252049a125cb67175e30d411cc3ed2a49071e174838f14ba0c9c0e386d10cd508ce7569051090a40fa114c76d0452121423b8ef084533ba423f910e844714540e083f70789084e89e913b0d4244c205bc56d1f81029e13180b7014e12d411c40e587de0392108c3dd069907be3398646838b0f641e141818e2a50d20bdc3070123005c0c0817b1a52063c048868707d60f2c0e284151006454c39e855b2716079e3398c7a838b06040bd818f01220d6c1f5837b18d6154c0558cf4830305ec1ad818106f60e146154181831e20ec5ca817b031e02441f58421031e154c691417b9d6e342a0a3c67307aa0fa41bd938a81bb16441f591d32a5220142f9817a81233adc003d353012203741838553197e2c5c6538cbb000e0d6c64e400787de0dec9ab88b1101a001ca2d8b771076317206ec09126a6151c6594091812215349a98cb481230c1c00b809128720e9c9a9835b29ce149450087a70a02235c06e8ca119320dec2108b7b0b2a4ecc0e580ed0aae1c743908455236601ec6b88cb081bb0d6c27993530886326a067c501037a053c90483291efd02469a98ca480930fb4a7f9490807b1cd4208803d16de0f84067809126be005c0a3815926a6012406e41598cf61d6c28e906281bb316462f817501b9051e1e583ef0a0e156c2d1818081bb316462f8c5d0dbe0562048c3e107961cd420882010b46141c06e859500920244a5e8a1c81bb033417b40cf977e25841e585a70a0e0fbc401915722a6075c9ce816b0daa316c34a8c8504e2005a01ec03d019e16441f780dd0162272206ec961071e0ba440181471009033e06e8c84807b00f4067820101bb452436f8c6c8123024462c40cf8b220fbc06e80cf0303195c4e440cf8796168c06740dda6a6110406e9148807b0d6c1f78181040255b42d1939d0e7a1b5c36e868318b60e3c2c881b107960fbc20882dd044a2a144e48803100a1afc336867103da1e7c30882ed282220440a280a9007a0cac2fb901683030f2c1f7914a82b3168c322939c813f1d64228405d8b4e0fec37781d68057008c02e809305960afc03e80d300560b2c04f405d80460b3c0158181038a084c0f7831d00ba08440ac81e6842707bc273837d03cd08461ff83d905d20ab419341c58302017416581c483030b3c165824a80bb10ac1c9800280570b3c165805d08561094110824b07fe0e4c17b83d503de0c7401581f90422084ca6683a1002217b4111839105e6139c0f383c10fc2060202ec2cb0a3a08cc11082cb04524ea421493471e92017427a94cd29020c12119c2cb059e08cc125c67305ed08ce11482cf07420b2c98c8f49268e4ea4119910b1f3a0c0c89f423380ba079a114c2cf039b))))) (q (q (q (ReplayFast.packedGroup 6 0x2261c794e2810f021c0094049813a042c1df403b861e0dcc1ba4035895a03fc009c03b009200d400981cf172901262a9818e806b005c0c78759002602240c7879d22ae00d40248393031e027c2928759175e074c26c80fa806b00d4056818f0eb2004c044c55304260222056c18f013e2fba01ac0ad03a200d40c7875919ba0f641c9936b18861e0c07d4049a70e231c02440ad802e063c2a9875900262e540a682f5011305947bf404999e60d3c69440358a9a063a009c18f00261d6401d40138026342c2ca8089276600d400a83ff009102269d980350b2a06d401d83dd002a4d64400804926b652fc084867b03ce375418c85532b4101266568d290d0e419c94184c51e822acc06c8bee8077004c68540358b2a06d4009872700b616ac9088aad0bae1d3c3a68697098a12e436a8017194622542c18be509e214cc06c84370401004e01a8b950b22004c0bd80ad031e32b434591d309d654a44e488050cda1e7ca0880a902f100d60248088802700ec694818f01a20fac01a834f0aa6004c00b4035831e00d400b40d1815a32b2024c18f0092005a056c089094a063a044c03b1a51016636c822480770fbc044825700762e541e48419142a05b45f78803100a169c4df915722a608ec44c873d0e76456c0eb8773277606fc342868301aa03440568133056a50c431a86b10ce2179a01dc257011230fc114818f002e2fbc4df81d9007632b467985471a46016467b8cd884af08a4559408984522acc0e88c3f0452063c2088257172a05b40444257802e02640408ea3037b0b6c13982dc811306f411d80888453063c0bd854d045108962a3820082db1e7c4028224811304040de93bb17de02240808225100a203412b88b102d9095e0c785a30402151c0e7416da73a05b40e7cd2328be005a0b6c18f0e6a06f420888990a8e45ac10086bf0dbe33cc0e7816d002d08ee2c88b94842705149ac829e83b30e141e5825681f7074c679819701f506ce0ba837b073105e60bc802f18f505e663d901b203e1a743509021203a118442540dd81ba05e47c784891f2105e624384851f2d01d624e8075027105de1be8cc6827f47741b5836700f604fc0ca409d813a0e141c1836c813b09241c082868113084c63d4059836a01641c781d9011209fa024c75307ea0d3c2a68783047500d62a68201069e33cc1bd875307ea0f2c3f98bee80272e54679837b0842348a005c5910b4a0fb40d983cb00921064a9289c9150a200c402866f22ae07b43cf81d7282205e40bb809d006a002c246860d0c6e004c12f84b10f921fec35982fd05cd08a65f783cb07da08a4131827104fa106213fc34f007a320213ec80322ae522c692427187da2b4441d8b032a5216342a98b4084c708041278016845308a410080172916455c40184348453005c16b83cb0452095e3f98d2484530fb44d5814306e2093c63e822919b9093e1e583ed29fe522a126c057137e03da027c209009d022620880888497164406d80de846f0f2c1ea82ba80e74a8c03988948013002424740c980c2459404a40af81923c5405782be84670fcc0d987f704ae22b2114c02f06c506661c180810331030e061827119f5087633983a881c70e4416780e3013504361ba810d09e9038e3ac80e2842b19cc60240e3859e4efc1ed80e2840b09d414a820508660a1a057c053015e0412109cab3015e2e5204ac63d25c1019e033809516f9082e782869b1e0d07ae2c98fbe83d3084c1c4869d0d3e44e20eac37b0702123a0bec17d002a04a408c80cd00364f542a48017038e0fac01141c781a606c61c08d630039064e066812882fb4fd40be818d8a9200720bec17d030f515c18285650929058e2698163089105f608c80d2825302cc0294119839a02ce75b801b02fa0fac0c38143016604a408c8307007a069a0c3c35b01660f2c0c38431092a0c1c11f82b706f60c120c3c12926be061c2c6801c830f005c08c817d06b60afc33980b307961cc40a388970a1a454cab6830708d505f68d88022816704a48d880b502fa02cc0ea8143083e144a059c0b302fa04a405a83eb02864fd424a94d3028d02ce0be8673025202d41e591b1060a134c0d8859122f60fac12c938b112e1fdc3e993f5061e0d2419983090166111a0bec129023202d45b78591236213841f5851d139102961f58259014a0fe2094c1190a3a19ec037901e82333adc183875b005e409a085c37506fe0a52077c51d29a65694451880d0aa103ae017918e81bf1a1c9e191411d4213dc45440cf8eb616d40454091945e1d6a019c519072d00c60959277164100be067809109d616a441d802f00620b342a685530aae03bc06f816f01d600cc08c810b0072175c390870b06d6023615c928e8067059407f829f1ee23ddc7418f730066355c046881881ff08a43b686ad102503ae04884eb01be05bc07780cf1076154c0b2802f069e155c2a68031059a0b448ee80eb0c9e03fc39092830072005c14e8187042e0ae40b4816d025208ca07fc0eb08e200bc37c82cd23ba024427580df02de033c41d855302ca155c2a6803105a20dac15c8217012e07a407f8017088a0c547b740eb859a477404884eb01be05bc077802f0aae154c2a680cf107600c416884732a1200340388217002e061c075836b0e1605f20c3c1650e42104c16940df81de00bc048834f0aae) (ReplayFast.packedGroup 6 0x2fc37540ef81de0c14232945706e903be00e8177091e08c4056945f00a61e740599157079a03bc344836f01160d5a0bbc187003904ee2fd813b2a6d05be86f90e3039e3b5a093d047207a071c828410f9df6073c88f403b8076122c1bb836c820f020c75940f1806203c46148377183503c693b817681df0f349c3848e81974144109903c807300e47538ead038e3aa2003d2ff000d00e601c903f039e412201cc1d9042640ea003c88906d5001601c8025000e041c017806f000a316c0658c0518ca0dfc6b18553190500160128007020e01bc2ca8025005e05b4065811b01de001418a8016800b01bca2d8531100a20242c691a10ee2025c2a6855319be07ec2e680f1000a4f4a077c02502da032c0378c1f01de358c2a98c4881df0e0400b40cb80de1654012935f002e03b42a680cb00860e14202822f17623124625869304b5032e1e585310b1a0d0c3f98bf28073009414d816c804b01bc2ab8759005e13ac9bc854d0cf60094077810f24bd0096037802f0aae13ac3ac802527664de42a6803902f60b3c936816f08a600d432784cf08e6032c093417b802e1d643ab82090e26059433d8227042a248c04383831dc5043e19d81e881df13ac982937881ab0f540fd838302a21b2418683bc810b02140418294814f021c3cc40a58ce60fbc12c80a505f6043c45485632725025e26e84ed01dd01be04b858d02f60614280802f002e147433d818f0166374c44f88a10fa21074ab4806f000254a2037c06f014e0e3c0bd8185078e0ba4202810507c209a406a4185805e0afa0bdc02f057e02cc03780a7012e16340bd829b003603dc06d833500ad05ee015801a81ab07cc1d240a781aa029c0bd80b3078905ee1bc802f014e025c2c680b301621454298414b8c9e439a053c0d500360354017809703a214041bc80a681ab025c017802b016603dc06a82bf0b1a036c02b40ef80261aa2070c3d707aa2dba04bc18d01c200bc11b80e1012e02cc0ff822900de00bc9af80ee81c301bc104802b00de0e4c1ec8097016600bc080825d003a4d7c368851f01c207e419382df0296069c0bd823e8297149c47b826f05de1b941f24097816601bc0178101012e00ac00e935f07b20ba41c786d108760c9c18b81f90dee03860708b6f07ca08fc10187cf2785038679a84f9034e037c177409780de0ba41c780b3005e05b4070840502960aec20583c5048e45ec44b83bf2686025c17c81aa8297052c082818507da09bc1778505070a0c4a0a5c2a70456052c233418587961064403879b10121f1c402879f0da20e3c1768145065607e42aa80170126021c1c2825103fa06b2070c06f005e4d7c070844b0432119411b8385030908a623281858896119c3f984ca81c3101c29b80ed0ad2078c8ae8185022a0382112c85726a249f2077c01701de006a110c08b0199004e32d80128427121c0094085810a004a106c4e3002507b6242801283cf120c00941d98902004a0ebc47f0025075623e8012839f11ec00941c788f2004a0dfc4770025048e244801281130ba40444039824600e204ac3e106a501860308094800f001c059410f87aa043a095c38106f63062018c12b00622bba09ac2b90cfd022e2a6808a81b303641e6408b8116014c09a93d50a9e004c27784e302da406a0bcc51d0cf60b6480f40d98a0a26ac1f240a7846e14548c2818e8077075401d408ba7aa02cc05380010116005c2a481c6814f04d400d408b814e022c1c7854d05d61bd406c81790a9202cc07b80b30a2a0f2c1b88417100a22642d881bf2b4a19b40e7802f017e0a4c0a4820d04cd073e4028899031d06fe1e5855b0b1a1b8c23281710899063e28e85e5003905e62a681050a9a029c059851f01b204d404583cb071e14541b8841710061bd4007852502f2109c16386bf0e3e4f541e4873502da407481181ed0c661824355860b0cde012a0bcc54d014e02cc09a808b071e036428a8371081a05b4813871f0e8a4074810869b0095036609a854d0035029e2a681cc811715340e686f501161d242d88751074e029c1d883288117153405993d5014e0bac2d88135011605b414094c92a4605e406c417b87ae244c8bd40a78a9e4f54053417983fe433c32d8295049209bc13585f104e9029e0bc871d031e15340bc8135014e19ec28e81d921a1029e09a854d028a046437a8549037e056c0ab83e10ec605ec277818f00260bac16080bf014e1d04014953508de0a04974928f092506fe07b801b07da5494082418f826a05b20bdc13502da05ec0c782eb050205e42a4854d026a073c0eb81be83b3033c0ff41d7823219b4067938305c6033c10c824904460e2a0e7c627037f033c0ff90cd21a21a84867418f82f6153409a845f02da07fc3d1417b8e3a05e617586f50a760b1c1d883a705021874a67416d85aa00bc16d41598442014a099c5530b9e1724954410b802a153410881968107020c0094109899a04b206ec01301ba21e462a40ff86b60e1c21c40fb801a004439f8194812f01f4029838f0eb614fc29280b30572024403c926f02e603ec0078097005e4b5416a40979eda40540d28ea3012e128438b8475202e195481140fb80fa014c05980fb0b02065c19783610de20ba437c875b1bce37a43bb815881f71c2c7db40d98a9e004a06ac20900dd034615e82910d960f02056c07d01a5)) (q (ReplayFast.packedGroup 6 0x1ac00b80a1015603ca050c13706360c4418f815b02ae4d7c1f093310b5a1a9c388914d023a155ca13803900f607d2036c005016a03fa012c01700da009405080b98aae020a053c01503790286080806b002a3a8c050860305b902861ca8ea500e706240784025802e005404e8025072a070480a4025804a01cc06080b90ab101ce00b801500da0404012819b015501b60128017002a03b4002806d013a029a036c0bf24f602ec8d88005002a01b4050807f072a01cc80a40ed804a005407680c101e503b6029806b0b2a009400b801501420e5404b82e500be498416481e50222499c0e5409780a6005404b827302ba0894141901480db02fc93d80bb236200542ca80a100da0e547528073844a04ac078402581da01cc8a38025002a03ce16e81f681db01cc8a3802500d6005c00a80ab85ba19ec751901f01020852039c025002e005402980cd112a01cc045820101a6235c00e85970ace0acc0798178804b009405940a7a02a0d6c1ca406d851a079499689170395017e2ca85ad00bd01ae035806d0aba3d54945406b8b5a4cb40f1806b074e3d6a04bc83b1515002e005810480df0014097403d821e4452017c3a726c500b62ea80ce804b0314002c06f0aa6001404b80251a2200b404b8005038e2fd2016c06f014e02ac9488115024200b41f680170b2a025c0028025005e05b4410803d02be0f1c401880522ae454c44c80f504aa1a249e0946102d61a0436a86bd035203b468040f58ce60d7201ec03d192102ae05580f5012e001400b84b301d903d605583ed002e025c002802f00de319c0a883810a06201c3cd81af180e155c04340ab812e001469540a78156029c1e58097000a005c0e3806f01ea2fcc5da855703d103d605383ed015600bc00b8005012e050c11c814f191502ae05381c7000a025c0178b6f16ba2e8c1f680aa814f001404b8025171e00140178097004a31d468b8017022e1e748ab83d3038e2fa4037855701ea347c3448cef02da101461d80a706e20e0c1548cd281eb01bc002802f012e009463a8d17002e0f4c0e38be9069e33bc0b8839906fa30ea076c58d048103a675381e71d59038674581d51d0d03567ba8f7702463a0a054c0d5015207b40f38ede81ab43e476e8213220502a676c812321f5025e2a6806e80d3414409881d70a7a4122033cfe103da3f72016c59501d900162928017005e00140338069005a025c03785570aa600bc033867b002e00140b98525038e02a47d782b90b02482411340a9838e01bc09b819d02ae3ebc14281ce812f01bc2ab802f0cf6005c00281730a4a071c04b808d1f5d025e0348067000a149400b802f005b00b407e948b007a455c40185ae80d314940e3801700de0d3c0cb800502e600bc33d8069005a3eba034c02f00ce19ec04b8525038e005c037834f032e080c002817300d23eba04bc06f0b2a4a44090882080d3522c3d5879f01ea55a40344067802e0014127820300ce00bc0128005015249fc6688c1b0b1a13cc00b8025005e318c339806f0b2a05cc2d28731112e227c8ab883d0ee214b404b845d1042335c31580e903b502a603780670b2a00bc08d8025002e02a46398c39028a07ec012802f18e619cc33d90890e42427a054c8d7002d019e0178025002e0014070820302a6019c5b78b7d16ca03545c64067804a005c03381730b4a01bcaa882ed07f60fcc3d080a9106e0ef468d834f19d9054ea4587f30f560e141c0879f16c6517c610414599a20e0c61c40a9802e0094017806f16fa318c66b83d3069e080c6638cd1240a1b9c83e4005815207bc00b81c7005e01bc0028b6f16aa19cc6b98144800b02a40e3802f02a602c40fc8735000907e60548153002e071c01781f91776235c1018bf283f3005c0e3806f04062fcc2c688d7028e2f641a78bce82a701bc0e38229028b154c5f940a9838e00945f381ef038e054c11582e916b6071c017806f26be04dc1f0929101622fcc0a280a909e61634ad2889d113e20dc3e885090d7e0c9c0fc8277177d08ae0e3801702a600bc037822b0b2a4d7c94880b117e604842c688210a6a2722115c3cb0a4a065c5ab837b02ea0d047ec875316c1054e012816d071e0dc40e3802f00de154c390871317e6054c2c68535045d07be0f7822a845f02c429841ef802e00bc1eb81c700de154c2ab8bf3029e07a40f78baa8457071c0128be68453005c0e38025005e2ef4a5c8bd08407154c03741bf840606fc0eb8eec84073bd40f6911083e707cc88241cf9d5e41040e7904a83fb3acc82281cf209d07ce77081ed21f907a61c280a6838f00940e0d1b102d900b6012802f0059032e0658eaa835b446ca848fe2829b1d640e94127a08a416c0df904e81b30d942a1838c819f049c067903f037e4122067c1e703aa40ea000d493019e01240d68105000202cc02992a302d603641df836d0556020412440d98166014c20d88050f3e0bb400b800b829a02b2000c1ad020a022c00583c500020362005c59106620704189800b04720d2c0a6836e83830efc0e0836d1afe102a0d6c105039a022c05981ad077e070420583c5068a1eac44c917b0be60aea0d6c3d700020c4c20b88050be60bbc27a87f3088106ae33d851d21e1033e06793e0831f020c0d6418d853600ac21e41878d6a1c920c2c3db00a601bcab7417b816603dc0b8805482ef) (ReplayFast.packedGroup 6 0xffc01f87eb0092071402240498016014c002861b0a4619da022c0010c962054006803f1fea01e40058053000a0814086871d02f63eda01fc00129064d44004800b00a600141ed843f23f21e4ca7a40098012012402540098002192c0058053000a00fc9a8957523be4774a77853f0eb60994004403f805e01ac38a875b0116029439182e9012e0f841d1402f8016014c9ca807c80130004325800b00a60014330861f02dd0006004804500020cfc0058053000a0e4c38e809a80130114000833f0016014c00280090122409a004c0150016014c00280a68003002401f802f00fe000403e407f805e00240058184805f01fc056802f0e3e000a017c0ad0156002403f83db008a002c029800523d203ac294802f023e044c26d942709321352056c07f0016014c00281c50726060404d40ab801201fc005815500a501fe004803f008a01fc03e81050016014c00281ff07ae50cc4029395002a002c02980050446105ca528541049100fe0058053000a0f8c0bb40098e3a002c029800500121c8c86b40098cf601148af800b00a600147f88371007e0024049823d215a1c548548301043a0f64a1a842c801301148af800b00a600147f88009020a00fc00a90f1214e1c543848755047a43bc830827504de086c30b86ab0c820cdc1eb85910c56036c3418648801300fc022915f0016014c00283dd0a3a19ecab780ab06e2026c2df87150e1250d48308ff1214e0cdc00440ab8cf614740058053000a43c438f90d0807f00540058053000a00fc053c07d011607fc02c8527032e1c7c7e5404b8016014c002806b0e3e405201fc331008a457c0058053000a3fc428e867b0096128c87890a7145e437438f8715007e4344877809d2b4d029638e805881470f5c1bb82e1014614ba050c25500ad021600a800b04de0a9413d824b04350116049800b00a6001402282fe8103005407b87f3081d01f63ad806b8016014c002902680b300540058053000a149c0bf404d90f200348be402b800a011c02640158252002e00b800b03a20052005c00b003604040408201005605d4050402b80fa002c012841b015a201c3cd818f01420fa42aa81b0804b00ec1c0802507990056005810100b20334005c081002a01ac01580f700fa002c7b6802508020b0c797402b820205643aa802b053601ac00a80ad020a040404082010a5e1e748a987e701ae55b4012846b02ea060c10d406b80fa0054056800b020a0404040820103a205cc035802b0b2235fa035cfa3026a3db200ac081002a01ac04285270bb502060be80f70442020404580a507fa0e4408080a7005610b41ed80ae814f074412640a58442021603584de8103020404580568103088403e80810a9203ba040c10102b226fc015807d0a92058c1ff85d280d70214035810101021782042c55700d704040ac802b053600543aa806a810302940808085002e020c04082010aaa073414388d7043102162a78085014b02e400b406b81ee015c4df802280b3005c04582010036093c07b404b8eb606aa01ec1bf0079007e00f8a9f00b22abc02582091575012e0358aa700a6012c53c9589031501ae00f8a9f00b201ac5574059809629e4029805915760d3c0598aa680b3007c54f83cb002e012c53c82af154e0ba41c7805922a64d0c9e084050679016600b804b14f2200c0559170803f005c0258a7900a6016455d834f01162a9c55b85a501f229ac00f805b155d01660258a7900a60294557839d00b22ad2052c0530316012c53c85a707f6014c0b985d908462a9c1088a6a8097014c00b804b153e029455393f5156e154c46b8ab4814b012c54f801700a6154c2b28ab48097014c025809f155d012e0258a9f014e2aec0298017016a26cc5538a6b0c062a4c05284088097005c0538abb00a6012c535855f26be2a9c55a858d04f22adc0a386d31525012e0538abb009602ae1c28a8a814f014c05580a6809726cc1f783c9117e014c0258421084e183c55a85470402168c1af80e50cc618e412940b581562aec02985650bb22ad42a38ab68157005c02983e9003e0dec2108ab50a8e02ac100401f80a629ac0598a792546225424b801f152502ce1e5808b04021694257801681570f5c02980ab154e06cc2a98ab481570d3c029401f8156007c0a18a6a8157014c1f480a7869e2a9a00fc01f00a50136026812e814708cc3ce40a181ee009402a405d82e60172036c00501350096036952b00da0094000406d83260e440368015020a15240508017048602cc0298201015a002c297879d22a6028c015956d0332086a051c19300da005405080170166014c12180ad00160e4405180a70435028e0c980a100da1524059820100a600540828017048602b4297879d22a6164400586470cda028c1c885a32726014c005827b014f02041c18ecd03223e1a051c3db002a041420381b704c20b2c0688383012502868d88193002a041405080b32902014a050c4e1034e01b42a484410b46064c00a81050b2202cc9c981cd11520ea43cf9367002d01b6012806d0166056404bc0010eb501b600e8015016604140299457015901ae0a6805280bf222406c4025804a0464012813700da00942af83e12662005c05380a100be01ac75180b9012d017e0538025026e056c2af83e1266216540da805f018e0a846dc80a30a7102860128015014e))) (q (q (ReplayFast.packedGroup 6 0x1040a5803525ea00cc39080808067012c01a92bf009600d4033803325ea0154037c01726ea077406a4041809600d4033803300824bd4037872100af005c00580571d5501be0258035093601cc02284d080674a5c019820f07c20222035c0a3013a048c7c94067809200d402580618f4e1152020c03525ea012c95f806e806b012c0338005008200d429e854321ce18040a5807b111201140358e2d0bd249140f8808524de03ec06e808d0b021c8410b8061002e1f94222408d800a01ac09f83b7011a00bc084408d800a021e14e8092810b010401a853d00ce001403581968083019c002928f00820214046853d019d019e8f9800b019500b601680670426048c7ed4081810e025c04081d71dfd021e894911f03b23bea040c1d5012d01a676e8edb03aa3b7a030c01d004a00da02bcf75034a40b2027c00500d5008602780570042075c829402180421c74782402180ae00840308ef31df2075477e406180c2048c0eb912080c344940ec911a80af00c4831404f8042412a026c02700a6160c04a89830bda114a015c02700f600ac0554021a0c600c4757802103da414a01fc71d0035008604380211cd2390c30f822c8043021c6e9803f096e410402b8dd3015a471426084bf1112126c0268021014e018201fc03f014a021c88b91db1fbe005c0d1872303e500fe02280a5010e374c027803f01021d8c8f28069002d00fe6e9849b007e142c2c1404fa38a021c26484c7009e222424d804d0042145c9078061a12e3d7c89a90c5226e3e6c0309167040d013e052808708da5424027920f002e47947cd819f1fd102960438eeb1dfa187c2298457001a013c43c4087810e029477540ada8d6011425b850e814f011425b8510814b029432c88891d9235846e991c5241e126c75e80211d1a00fc28b850b008a133478185831cfe081c26387b501923c02043cdd30246410400b8087014a22248e2920f093600fc28b850b01563e640cf80a68157011425b8090814f048c22e8dd31cc242f47fc912d035a1334103864f1eba1ed489591652479029600b853d241e05a2051c0e11d1102860028098813f007404c409d83b207547444097a246048c77a4093812643c204ac03f00a6142c0484093a1d61a6c87a40918046160a032c065002d01de816902f03ce40a2016ce991d2a079c74d402b8282130425e88928003000404c8001001600c4025871d2392032a000c01d000a0a74000804908e601c403b812c800300ac38e8000805700ac9834001805a0002047c10b0001022e0998000810b0314000408183d6000203fc09f000101f6108800080e702dc000406b88720002031c5870001016e02d800080b30ac40004057ab82000202ad28b0001014e2e48000809f151c000404b8aa60002024c54d000101162d48000807f164c000403b8eb2000201bc5d7000100c62ea8000805f174400040278b9e0002012c5950001008e0008557006d0076275800080374a0c000401589f60002009c0730061002e106801e8013451c00040038aae000600580530006000400d83db003a0ffc0718009036a02fc00995bc8013041400a80f70036002c029801d01c60ffc00480010006005c002839f06aa028c235401d8046006c001800b00a6009408281df085e009c00b80550aca0072013c00101a5009601280090002000c136800b004e0eac06f8354804f009400b80090a5e1e748a98056804b005407b401b801201f2009c13b0af500260058053000600242fc808b0002005c00a8013078a009401f40138016014c00180090bf2006c00983d10116005c1c080808027022c00180090016014c2fc8001002e0db41b783cb013a1fca004c0030016014c00286130116005c000803b002a065c293800b00a600141ca8fca800300540058053000a004c0228001001207fc024808b0a4e3f2a004c001005e14fc03c8a2e800300bc00580530006009c05f8013000200143ad90eb011e0022017c00b00a6000c01380bf005e0252024c013002a01f40458196808b1c84009804500f900fe1e58080804f004c00b80150016014c002806b0eb6025c0bd808b0bb5004e1c980270016014c002914f0006071402c8149053a08d402483b12a6a21bc04d804b005e005c00a8013012a4d342b58569007e149c0b88339094e01dc7ac403f8016014c0028fa28027009c00b800b00a600148a7804f0006071402c8149053a08d402483b12a6a19d4333886f07ce012c000810502f6021401f857f00263eb202cc00b00a6000c05f8105000a013c0e283b12a6a453c0258027002e000402c817b1f4a3e847d68245010901660058053000600148a780bd038a009c00094a3239a4da413284570071015e9e1805680970e4c001800b00a600140e2804b02920ecc1ef80630cea199c43783b1229e005404d8059024a059c1944059802a4a240cb800b00a615fc947404b8016014c00180bf020a00148a7816b009e009c9d6839300920d8c3d580a08093005c00a800b00a6001426b826f1d020f3a022c08b27c2016201fc347004e000c00b800b00a600141b188a90f5651142019393039100be001800b01ce014a013c18d005e000a004c0130125000e005867b0a3a014c002901e80030004325800b00a60014004803f01c653bc013871d0005009e3178709004d00fe00480010016014c00293512906) (ReplayFast.packedGroup 5 0xc024804b00ae00e4030801d0096000c000872300ae00e495f80550e420e3c00b81dd1efd00060098003002e00540128001000e009c0178005001601c4962807703423dc482f81e720b5002e05481a301d23aaa003c023004a000400a8017000601240058007003600b40184007802e001c2609323018500c600580250002005400b80750062006e6dd81a31a89002e005870b0035002e01f80250002000c02480151112005c0198035009e000c0128013002e000405481a300163aaa01ac36b018500ce0018049002a2224012836b0046000400b804b0186040c2fa8045036e078450084cd0b7a54c2012c003002a00ac8ed80328003005400b80030092012c0008f2310f200140118035036a19ac09c40058006012400a88890e1e0dac43c8f23002e001402580250cd6010c24e403580021c740228037005b005400180491e46005c03a84b70079000600a80170026000c000802d00ea3684018c023004e014c0188049009612dc055808b027a1ae40c340018006027c0018015009201c498a8035000600047f381e71fd50006001800100823f847f2869b1fc501060f38fac806b004c7d340158026000c00a8035006207f200fc083003d00f6147808a806b000c04f40158026000c067871d024d004e00180490096483c0098015006900ee0e18fb6806b005c49e8074802b0ae422a4013806a014c0098003002a101c0f18891004612ec0264015800600d400e80530076483c02480150f4e01d400b403b808e1c6a01ac0030096018c001804b23ca000c0258015008e014403740158006012c22a4013802606e41da83bb036e012401a819500f200541b34035876a0eec1b480158e16379a009c00300964a5c6b783ad07760c9400280131b7500160018049009600d424d8015007601b402b80050082000c02d802c802b00d401d806d00ae00140208049002e000c0258879007a0054335403d80da00f202dc03b00da015c00295a90082012400b80030402016c30a8083041a3bea02dc003009200d401d806d00ae00140208017009601f402f8165007b002c5544035807601b402b8041000600f401d806d00ae001400b8035093e058201ac00300964a5c01d806d00ae00140208049002e00d4028916908b21c94033807d00b60d42033c16524920f64ab1405780060262002c03b00060014050809a800b023c020803b0006012c04d8067000a059402b40678076012403f81d3032d010600e8003013200ec00b801d0006041c00f402b804638b40154035806a0104554819f034a075c7e84041806a01a455481a11d36075474b4033809200ca01ac0a300d63e540eb8f968067)) (q (ReplayFast.packedGroup 3 0x4d2414e800908e619ac00c8065000d0046001804b00920004002800b003a12fc00b87210e46007c1058eac801f00043898005097e0164001802b09824c8c00b804b0092002c00e8371040219ec01080fd158602c4041805c801b01240018005001a000400c8473097e1c843918086801b01240258003004e0014000800b00a6003400780ab09fe17ec2f684bf0e421c8c33a8092801f06ec0da81b900ca19ac014400d896e00440068b711b6e0242005c027003a0284081821f0bea00446db800789fe02aa002c01d00021c8c001800500ae483c01c4005800a0004389800f003a1c84024803b0401001600e80010e46) (q (ReplayFast.packedGroup 1 0xc024804b000e416c82f81e7024641142488eb2800f001400087210e46000c82d905f03aa413a002c04b0092000c002800b004e003400780110516) (ReplayFast.packedGroup 0 0x1400087210e46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30705 : (runProg 6 (evenMask 217) (s30705,get4 s30705 0) p30705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h64 h76 h80 h84 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30705 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R (R Z7408 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z897,Z4512,Z897,Z897⟩,⟨(R u93 Z1582 93),Z5302,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2518 113),(R Z6404 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z158,Z3847,(R Z7509 u24 24),Z158⟩,⟨Z1132,(R Z4785 u84 84),Z1132,Z1132⟩,⟨Z1828,Z5472,Z1828,Z1828⟩,⟨Z2787,(R Z6747 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4100 u76 76),Z7699,Z353⟩,⟨Z1322,(R Z4955 u76 76),Z1322,Z1322⟩,⟨Z2136,Z5687,Z2136,Z2136⟩,⟨Z3044,Z6874,Z3044,Z3044⟩⟩,⟨⟨Z537,(R Z4310 u84 84),Z537,Z537⟩,⟨Z1425,(R (R Z5118 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2326 109),Z6108,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z29 65)⟩,⟨Z945,(R (R Z4595 u38 38) u102 102),Z945,Z945⟩,⟨Z1639,(R Z5345 u84 84),Z1639,Z1639⟩,⟨(R u113 Z2552 113),(R Z6464 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R Z7567 u24 24),(R u65 Z221 65)⟩,⟨Z1167,Z4833,Z1167,Z1167⟩,⟨(R u108 Z1859 108),Z5531,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2852 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z395,(R (R Z4155 u38 38) u102 102),Z7782,Z395⟩,⟨Z1350,(R Z4980 u76 76),Z1350,Z1350⟩,⟨Z2182,Z5746,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6948,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z568,Z4370,Z568,Z568⟩,⟨(R u29 Z1475 29),(R (R Z5164 u38 38) u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3454,(R (R Z7294 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R (R Z7448 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z993,Z4676,Z993,Z993⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),Z6548,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,(R (R Z4014 u38 38) u102 102),Z7610,Z290⟩,⟨Z1196,Z4889,Z1196,Z1196⟩,⟨(R u103 Z2010 103),Z5572,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u62 Z2952 62),(R Z6806 u24 24),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4211,(R Z7851 u64 64),(R u65 Z447 65)⟩,⟨Z1381,(R Z5014 u76 76),Z1381,Z1381⟩,⟨Z2230,Z5964,Z2230,Z2230⟩,⟨Z3242,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R Z695 u16 16),Z4418,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z5217,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3503,Z7314,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R (R Z7481 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z4750 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1787 u39 39),Z5426,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6612,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4068 u76 76),(R Z7654 u24 24),(R Z323 u39 39)⟩,⟨(R u29 Z1255 29),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,(R (R Z5619 u38 38) u102 102),Z2048,Z2048⟩,⟨Z3019,Z6834,Z3019,Z3019⟩⟩,⟨⟨(R Z506 u76 76),Z4252,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1405,Z5072,Z1405,Z1405⟩,⟨(R u45 Z2302 45),Z6012,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3319,(R Z7162 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z772 u80 80),Z4467,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5253,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2500 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3568,Z7371,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R (R Z7412 u16 16) u80 80),(R u1 Z15 1)⟩,⟨Z908,(R (R Z4520 u38 38) u102 102),Z908,Z908⟩,⟨(R u93 Z1592 93),(R Z5322 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3854,Z7517,Z163⟩,⟨Z1136,(R Z4789 u84 84),Z1136,Z1136⟩,⟨Z1837,(R (R Z5480 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2802,Z6756,Z2802,Z2802⟩⟩,⟨⟨Z366,(R Z4118 u76 76),Z7718,Z366⟩,⟨Z1329,(R Z4960 u76 76),Z1329,Z1329⟩,⟨(R Z2159 u44 44),Z5701,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3083 124),Z6887,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z554,Z4322,Z554,Z554⟩,⟨(R Z1436 u60 60),Z5133,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6173 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3393,Z7240,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R (R Z7434 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z959,(R (R Z4599 u38 38) u102 102),Z959,Z959⟩,⟨Z1647,(R Z5352 u84 84),Z1647,Z1647⟩,⟨(R u113 Z2556 113),Z6496,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3882,(R Z7575 u24 24),Z247⟩,⟨(R Z1172 u24 24),Z4843,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1863,Z5536,Z1863,Z1863⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z6784 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z402,Z4188,(R Z7807 u64 64),Z402⟩,⟨Z1356,(R Z4986 u76 76),Z1356,Z1356⟩,⟨Z2209,(R (R Z5760 u38 38) u102 102),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6957,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4378,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5186,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6272,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3460,(R (R Z7298 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R (R Z7455 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1003,Z4707,Z1003,Z1003⟩,⟨Z1712,(R (R (R Z5383 u38 38) u84 84) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6561,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4030,(R Z7626 u64 64),(R Z297 u102 102)⟩,⟨Z1200,(R Z4907 u76 76),Z1200,Z1200⟩,⟨(R u103 Z2016 103),(R (R Z5589 u38 38) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 Z2965 62),Z6813,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z465,Z4216,Z465,Z465⟩,⟨Z1385,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1385,Z1385⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5974,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3258,Z7086,Z3258,Z3258⟩⟩,⟨⟨(R Z719 u80 80),Z4424,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),Z5229,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2466 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3521,Z7324,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7486 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4757,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z5438,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,(R Z4074 u76 76),(R (R Z7666 u24 24) u64 64),Z331⟩,⟨(R u93 Z1281 93),(R (R Z4938 u76 76) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2063 103),Z5646,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3023 u60 60),Z6842,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4260 u84 84),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1409,(R (R (R Z5079 u38 38) u84 84) u102 102),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z6028 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R Z7187 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4472,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5262,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3574,Z7383,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7421 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),Z4535,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1606,(R (R (R Z5331 u38 38) u84 84) u102 102),Z1606,Z1606⟩,⟨(R u49 Z2528 49),Z6434,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7527,(R (R Z188 u76 76) u84 84)⟩,⟨Z1143,(R Z4798 u84 84),Z1143,Z1143⟩,⟨Z1848,Z5498,Z1848,Z1848⟩,⟨(R u103 Z2829 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4124,(R Z7740 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨Z1336,(R Z4967 u76 76),Z1336,Z1336⟩,⟨Z2171,(R (R Z5719 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u124 Z3087 124),Z6921,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z558,(R (R Z4336 u38 38) u102 102),Z558,Z558⟩,⟨(R u124 Z1446 124),Z5143,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6192,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3422,Z7251,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R (R Z7439 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z980,(R (R Z4617 u38 38) u102 102),Z980,Z980⟩,⟨(R Z1655 u80 80),(R Z5357 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6516,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z264,Z3886,Z7582,Z264⟩,⟨Z1179,Z4858,Z1179,Z1179⟩,⟨(R (R Z1894 u38 38) u39 39),Z5550,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u49 Z2908 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z406,Z4198,(R Z7814 u64 64),Z406⟩,⟨Z1360,(R Z4997 u76 76),Z1360,Z1360⟩,⟨(R u108 Z2217 108),(R (R Z5802 u38 38) u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7056 u24 24),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4387 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R (R Z5199 u38 38) u84 84) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,(R (R Z7303 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R (R Z7462 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R Z1010 u24 24),(R Z4736 u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1737 u38 38),(R Z5398 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2614 113),Z6580,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,(R Z4051 u76 76),(R Z7638 u24 24),Z302⟩,⟨Z1241,(R Z4911 u76 76),Z1241,Z1241⟩,⟨(R u103 Z2024 103),Z5601,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 Z2988 124),(R Z6820 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z475,Z4227,Z475,Z475⟩,⟨Z1394,(R Z5046 u76 76),Z1394,Z1394⟩,⟨(R u108 Z2279 108),(R Z5984 u24 24),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3263,(R Z7094 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z724,(R (R Z4434 u38 38) u102 102),Z724,Z724⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5236,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2473 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3531,Z7344,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7490,(R u65 Z118 65)⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨(R u103 Z1810 103),(R (R Z5455 u38 38) u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6672 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4080 u76 76),(R (R Z7681 u24 24) u64 64),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),(R (R Z4942 u76 76) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨(R u124 Z3029 124),Z6850,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z518,(R Z4272 u84 84),Z518,Z518⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z6056 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3335,(R (R Z7192 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4487,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5271,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3582,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u65 Z25 65)⟩,⟨Z934,(R (R Z4556 u38 38) u102 102),Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5340 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6448 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3874,Z7553,(R (R Z192 u76 76) u84 84)⟩,⟨Z1147,(R (R Z4817 u38 38) u102 102),Z1147,Z1147⟩,⟨Z1854,Z5520,Z1854,Z1854⟩,⟨(R Z2835 u120 120),Z6771,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z385,Z4143,Z7770,Z385⟩,⟨Z1345,(R Z4973 u76 76),Z1345,Z1345⟩,⟨(R u108 Z2177 108),Z5733,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4350,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),Z5152,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6216,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3433,Z7267,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z4651,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5366 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),Z6528,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z4002,Z7597,Z281⟩,⟨Z1184,(R (R Z4871 u38 38) u102 102),Z1184,Z1184⟩,⟨(R u103 Z2006 103),(R (R Z5558 u38 38) u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2933 113),Z6795,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4206,(R Z7836 u64 64),(R u65 Z434 65)⟩,⟨Z1370,(R Z5006 u76 76),Z1370,Z1370⟩,⟨(R u108 Z2222 108),Z5846,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7070 u16 16) u24 24) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4399,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5207 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3495,(R Z7308 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3763,(R (R Z7466 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4740 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z5419,Z1762,Z1762⟩,⟨Z2628,Z6593,Z2628,Z2628⟩⟩,⟨⟨Z308,(R (R Z4059 u76 76) u84 84),(R Z7643 u24 24),Z308⟩,⟨(R Z1251 u120 120),(R Z4920 u76 76),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2028 103),(R (R Z5608 u38 38) u102 102),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3012,Z6829,Z3012,Z3012⟩⟩,⟨⟨Z492,Z4234,Z492,Z492⟩,⟨Z1401,Z5062,Z1401,Z1401⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5996,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 Z3309 124),(R Z7116 u24 24),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4450,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5246,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3542,(R Z7352 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨(R Z1119 u24 24),(R (R Z4775 u38 38) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,Z5463,Z1821,Z1821⟩,⟨(R (R Z2783 u102 102) u120 120),Z6704,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4087 u38 38) u76 76) u102 102),Z7689,(R u103 Z344 103)⟩,⟨Z1311,(R (R Z4951 u76 76) u84 84),Z1311,Z1311⟩,⟨(R u109 Z2116 109),(R (R Z5673 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3034 124),Z6858,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z530,(R (R (R Z4280 u38 38) u84 84) u102 102),Z530,Z530⟩,⟨Z1418,Z5110,Z1418,Z1418⟩,⟨(R u109 Z2321 109),Z6080,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7197 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z883,Z4494,Z883,Z883⟩,⟨(R u29 Z1568 29),(R (R Z5284 u38 38) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z7403 u16 16) u80 80),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7409 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z905,(R (R Z4517 u38 38) u102 102),Z905,Z905⟩,⟨(R u93 Z1583 93),Z5306,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z159,Z3848,(R (R Z7511 u24 24) u64 64),Z159⟩,⟨Z1133,(R Z4786 u84 84),Z1133,Z1133⟩,⟨Z1830,(R (R Z5474 u38 38) u102 102),Z1830,Z1830⟩,⟨(R u56 Z2789 56),(R (R Z6749 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z354,(R Z4102 u76 76),Z7706,Z354⟩,⟨Z1323,(R Z4956 u76 76),Z1323,Z1323⟩,⟨Z2156,Z5688,Z2156,Z2156⟩,⟨Z3051,Z6875,Z3051,Z3051⟩⟩,⟨⟨Z538,(R Z4312 u84 84),Z538,Z538⟩,⟨Z1427,Z5122,Z1427,Z1427⟩,⟨(R u109 Z2328 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3384,Z7209,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3652,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z30 65)⟩,⟨Z953,(R (R Z4596 u38 38) u102 102),Z953,Z953⟩,⟨Z1641,(R Z5346 u84 84),Z1641,Z1641⟩,⟨(R u113 Z2553 113),(R Z6472 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R Z7570 u24 24),(R u65 Z227 65)⟩,⟨(R Z1169 u24 24),Z4837,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,Z5532,Z1860,Z1860⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z398,(R (R Z4156 u38 38) u102 102),(R Z7786 u64 64),Z398⟩,⟨Z1353,(R Z4981 u76 76),Z1353,Z1353⟩,⟨Z2187,(R (R Z5754 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6949,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z573,Z4372,Z573,Z573⟩,⟨(R u29 Z1477 29),Z5172,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3455,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R (R Z7451 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z997,Z4690,Z997,Z997⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5376 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,(R (R Z4015 u38 38) u102 102),(R Z7611 u64 64),Z294⟩,⟨Z1197,Z4897,Z1197,Z1197⟩,⟨(R u103 Z2011 103),Z5576,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2953 62),Z6807,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z455,Z4212,Z455,Z455⟩,⟨Z1382,(R Z5015 u76 76),Z1382,Z1382⟩,⟨Z2235,Z5968,Z2235,Z2235⟩,⟨Z3244,Z7082,Z3244,Z3244⟩⟩,⟨⟨Z714,Z4420,Z714,Z714⟩,⟨Z1500,Z5222,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6312 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3505,Z7316,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3771,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R Z4752 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1788 u39 39),Z5432,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z325 u39 39),(R Z4070 u76 76),(R (R Z7659 u24 24) u64 64),(R Z325 u39 39)⟩,⟨(R u29 Z1266 29),(R Z4931 u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u56 Z2049 56),(R (R Z5620 u38 38) u102 102),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3020 u60 60),(R Z6838 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4254 u84 84),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,(R Z5075 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6016,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3320,(R Z7169 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z773 u80 80),Z4468,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z5257,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3569,Z7372,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7415 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z926,Z4527,Z926,Z926⟩,⟨(R u93 Z1593 93),(R Z5327 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),Z6426,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z164,Z3855,(R Z7521 u64 64),Z164⟩,⟨Z1137,(R (R (R Z4790 u38 38) u84 84) u102 102),Z1137,Z1137⟩,⟨(R Z1840 u44 44),Z5488,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2805,Z6758,Z2805,Z2805⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4119 u76 76),(R Z7726 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1330,(R Z4961 u76 76),Z1330,Z1330⟩,⟨(R u108 Z2164 108),(R (R Z5708 u38 38) u102 102),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6903,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z555,(R (R Z4333 u38 38) u102 102),Z555,Z555⟩,⟨(R Z1437 u60 60),(R (R Z5139 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2333 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3394,(R Z7247 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R (R Z7435 u16 16) u80 80),Z35⟩,⟨Z960,(R (R Z4602 u38 38) u102 102),Z960,Z960⟩,⟨Z1650,(R Z5353 u84 84),Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z6500,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z3883,(R Z7576 u24 24),Z249⟩,⟨(R Z1173 u24 24),Z4844,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z1864 108),Z5537,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2895 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4190 u84 84),Z7808,(R Z403 u80 80)⟩,⟨Z1357,(R Z4991 u76 76),Z1357,Z1357⟩,⟨(R Z2210 u44 44),(R (R Z5796 u38 38) u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6958 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4384,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5193 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),(R Z6292 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3462,(R (R Z7299 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R Z7456 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨Z1726,(R (R (R Z5384 u38 38) u84 84) u102 102),Z1726,Z1726⟩,⟨(R u113 Z2605 113),Z6564,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4031,(R Z7629 u64 64),(R Z298 u102 102)⟩,⟨Z1229,(R Z4908 u76 76),Z1229,Z1229⟩,⟨(R u103 Z2019 103),Z5593,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2970 u60 60),(R Z6817 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z470,(R (R Z4218 u38 38) u102 102),Z470,Z470⟩,⟨Z1388,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1388,Z1388⟩,⟨(R u108 Z2273 108),Z5976,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3259,Z7089,Z3259,Z3259⟩⟩,⟨⟨(R Z720 u80 80),Z4426,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5230,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u108 Z2467 108),(R (R Z6318 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3524,(R Z7332 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4759 u38 38) u102 102),Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5444,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),Z6660,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4075 u76 76),(R (R Z7677 u24 24) u64 64),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),(R (R Z4939 u76 76) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2065 103),(R (R Z5654 u38 38) u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3024 u60 60),Z6843,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z512,(R Z4262 u84 84),Z512,Z512⟩,⟨Z1410,(R Z5081 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,(R (R Z7188 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4476,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5263,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7387 u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),Z4550,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5333 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2529 49),Z6436,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3866,Z7529,(R Z189 u76 76)⟩,⟨Z1144,(R (R Z4804 u38 38) u102 102),Z1144,Z1144⟩,⟨Z1851,Z5502,Z1851,Z1851⟩,⟨(R u103 Z2830 103),Z6768,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z380,Z4130,Z7742,Z380⟩,⟨Z1341,(R Z4968 u76 76),Z1341,Z1341⟩,⟨(R u108 Z2173 108),(R (R Z5720 u38 38) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6932 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4343,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 Z1452 124),Z5147,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2356 109),Z6200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7257,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R (R Z7440 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),(R (R Z4618 u38 38) u102 102),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1656 u80 80),(R Z5358 u84 84),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),Z6518,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3975 u76 76),Z7583,(R Z270 u38 38)⟩,⟨Z1180,(R (R Z4859 u38 38) u102 102),Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5552 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2913 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4200,(R Z7817 u64 64),(R u1 Z408 1)⟩,⟨Z1362,(R Z5001 u76 76),Z1362,Z1362⟩,⟨(R u108 Z2218 108),(R (R Z5806 u38 38) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7057,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4388 u38 38) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R Z5201 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,(R (R Z7304 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R (R Z7463 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),(R Z4737 u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1759 u102 102),(R Z5402 u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2615 113),Z6584,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z303,(R Z4052 u76 76),(R Z7639 u24 24),Z303⟩,⟨(R Z1248 u84 84),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2025 103),Z5602,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2997 u126 126),(R Z6821 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z476,Z4229,Z476,Z476⟩,⟨Z1395,(R Z5050 u76 76),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5986,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3296 124),(R Z7106 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4435 u38 38) u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5238 u38 38) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,(R (R Z6330 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3536,Z7345,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,Z7491,(R u65 Z125 65)⟩,⟨(R Z1116 u24 24),Z4771,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1815,Z5457,Z1815,Z1815⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6680,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z340,(R Z4083 u76 76),(R Z7682 u24 24),Z340⟩,⟨Z1304,(R (R (R (R Z4943 u38 38) u76 76) u84 84) u102 102),Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5663 u38 38) u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),Z6851,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z519,(R Z4275 u84 84),Z519,Z519⟩,⟨Z1414,Z5101,Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R Z7193 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4490,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5278 u38 38) u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,(R (R Z7400 u16 16) u80 80),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3645,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u65 Z26 65)⟩,⟨Z936,Z4567,Z936,Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5341 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6452 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3875,Z7555,(R (R Z193 u76 76) u84 84)⟩,⟨Z1148,Z4821,Z1148,Z1148⟩,⟨(R u108 Z1855 108),(R (R Z5523 u38 38) u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2841 56),Z6773,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z389,Z4146,Z7771,Z389⟩,⟨Z1347,(R Z4974 u76 76),Z1347,Z1347⟩,⟨(R u108 Z2178 108),Z5737,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4351,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5158 u38 38) u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2382,Z6220,Z2382,Z2382⟩,⟨Z3434,Z7278,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R (R Z7444 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z988,Z4656,Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5367 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6532 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,Z4004,Z7606,Z284⟩,⟨Z1190,(R (R Z4875 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u103 Z2007 103),Z5566,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2934 113),Z6800,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4207,(R Z7839 u64 64),(R u65 Z440 65)⟩,⟨Z1374,(R Z5007 u76 76),Z1374,Z1374⟩,⟨(R u108 Z2223 108),Z5856,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7071 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4400,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,(R (R Z6306 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3498,Z7309,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1763 u102 102),(R (R Z5422 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2647 56),Z6596,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z314,(R (R Z4060 u76 76) u84 84),(R Z7646 u24 24),Z314⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4923 u76 76),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u103 Z2029 103),Z5610,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3015,Z6830,Z3015,Z3015⟩⟩,⟨⟨Z502,Z4235,Z502,Z502⟩,⟨Z1402,(R (R Z5064 u38 38) u102 102),Z1402,Z1402⟩,⟨(R u45 Z2297 45),Z6000,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7127 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z750,Z4451,Z750,Z750⟩,⟨(R u93 Z1528 93),Z5248,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2493 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3559,Z7354,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R Z7501 u24 24),(R u65 Z129 65)⟩,⟨(R Z1121 u24 24),Z4777,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,(R (R Z5464 u38 38) u102 102),Z1822,Z1822⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6732,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4088 u38 38) u76 76) u102 102),Z7691,(R u103 Z345 103)⟩,⟨Z1316,(R Z4952 u76 76),Z1316,Z1316⟩,⟨(R u109 Z2121 109),(R (R Z5674 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3035 124),(R Z6862 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z531,(R Z4293 u84 84),Z531,Z531⟩,⟨Z1419,Z5114,Z1419,Z1419⟩,⟨(R u109 Z2322 109),Z6084,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,(R (R Z7199 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z894,Z4495,Z894,Z894⟩,⟨(R u29 Z1569 29),Z5293,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,(R (R Z7405 u16 16) u80 80),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z12 1)⟩,⟨Z906,(R (R Z4518 u38 38) u102 102),Z906,Z906⟩,⟨(R u93 Z1590 93),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z160,Z3850,Z7512,Z160⟩,⟨Z1134,(R Z4787 u84 84),Z1134,Z1134⟩,⟨Z1831,(R (R Z5475 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u56 Z2792 56),Z6754,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z357,(R Z4103 u76 76),Z7707,Z357⟩,⟨Z1327,(R (R (R Z4957 u38 38) u76 76) u102 102),Z1327,Z1327⟩,⟨(R Z2157 u44 44),Z5693,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3079 124),(R Z6877 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z550,Z4314,Z550,Z550⟩,⟨Z1430,Z5126,Z1430,Z1430⟩,⟨Z2329,(R (R Z6112 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3385,Z7219,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z31 65)⟩,⟨Z954,(R (R Z4597 u38 38) u102 102),Z954,Z954⟩,⟨Z1643,(R Z5347 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2554 113),(R Z6476 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R Z7572 u24 24),(R u65 Z232 65)⟩,⟨(R Z1170 u24 24),Z4838,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u108 Z1861 108),(R (R Z5533 u38 38) u102 102),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z6782 u16 16) u80 80),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z400 u80 80),Z4167,Z7803,(R Z400 u80 80)⟩,⟨Z1354,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1354,Z1354⟩,⟨Z2189,(R (R Z5755 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u124 Z3100 124),Z6950,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z579,Z4374,Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),Z5173,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),Z6244,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3456,(R (R Z7296 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z998,Z4692,Z998,Z998⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5377 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6556,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4016 u38 38) u102 102),Z7618,(R Z295 u102 102)⟩,⟨Z1198,(R (R Z4905 u76 76) u84 84),Z1198,Z1198⟩,⟨(R u103 Z2013 103),Z5580,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2963 62),Z6810,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z459,Z4213,Z459,Z459⟩,⟨Z1383,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1383,Z1383⟩,⟨Z2241,(R (R Z5970 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3246,Z7084,Z3246,Z3246⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨(R u29 Z1501 29),(R (R Z5226 u38 38) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6313 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3506,(R Z7320 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R (R Z7484 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4753,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1789,(R (R Z5434 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R Z6626 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,(R Z4071 u76 76),(R Z7664 u24 24),Z328⟩,⟨(R u29 Z1267 29),(R Z4932 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 Z2050 56),(R (R Z5624 u38 38) u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3021 u60 60),Z6839,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4256 u84 84),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1407,(R Z5077 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2308 45),Z6020,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3321,(R (R Z7173 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z774 u80 80),Z4470,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1552 u126 126),Z5258,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2504 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3570,Z7373,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7417 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z927,Z4530,Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5329 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z6428,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z165,Z3856,Z7522,Z165⟩,⟨Z1140,(R Z4792 u84 84),Z1140,Z1140⟩,⟨Z1845,Z5489,Z1845,Z1845⟩,⟨(R u103 Z2827 103),Z6759,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4120 u76 76),Z7733,(R (R Z377 u16 16) u24 24)⟩,⟨Z1333,(R Z4965 u76 76),Z1333,Z1333⟩,⟨(R u108 Z2166 108),Z5712,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3085 124),(R (R Z6917 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z556,(R (R Z4334 u38 38) u102 102),Z556,Z556⟩,⟨Z1440,Z5141,Z1440,Z1440⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6176 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3395,Z7248,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,(R (R Z7436 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z962,(R (R Z4603 u38 38) u102 102),Z962,Z962⟩,⟨(R Z1653 u80 80),(R (R (R Z5354 u38 38) u84 84) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),Z6510,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z3884,(R (R Z7577 u24 24) u64 64),Z258⟩,⟨Z1175,Z4849,Z1175,Z1175⟩,⟨Z1867,(R (R Z5542 u38 38) u102 102),Z1867,Z1867⟩,⟨(R u49 Z2902 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4191 u84 84),Z7809,(R Z404 u80 80)⟩,⟨Z1358,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1358,Z1358⟩,⟨(R Z2211 u44 44),(R (R Z5797 u38 38) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4385 u38 38) u102 102),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5194 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3463,(R (R Z7301 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7459 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1005,(R Z4733 u76 76),Z1005,Z1005⟩,⟨(R Z1735 u38 38),(R (R (R Z5385 u38 38) u84 84) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2612 113),(R Z6568 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4032,(R Z7635 u24 24),(R Z299 u102 102)⟩,⟨Z1230,(R Z4909 u76 76),Z1230,Z1230⟩,⟨(R u103 Z2021 103),Z5597,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2976 124),(R Z6818 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z471,(R (R Z4219 u38 38) u102 102),Z471,Z471⟩,⟨Z1391,(R Z5037 u76 76),Z1391,Z1391⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5978,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3260,Z7090,Z3260,Z3260⟩⟩,⟨⟨(R Z721 u80 80),Z4427,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z5234,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R (R Z6320 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3527,(R Z7341 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1095,Z4763,Z1095,Z1095⟩,⟨(R u103 Z1808 103),(R (R Z5445 u38 38) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2734,Z6664,Z2734,Z2734⟩⟩,⟨⟨Z334,(R Z4076 u76 76),(R Z7678 u24 24),Z334⟩,⟨(R u93 Z1287 93),(R (R Z4940 u76 76) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2074,Z5656,Z2074,Z2074⟩,⟨(R u124 Z3026 124),(R Z6847 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z513,(R Z4266 u84 84),Z513,Z513⟩,⟨Z1411,(R Z5083 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2315 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4478 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z5267,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3577,(R Z7391 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R Z4553 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5335 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z6440,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3868,Z7533,(R Z190 u84 84)⟩,⟨Z1145,Z4808,Z1145,Z1145⟩,⟨(R u108 Z1852 108),(R (R Z5512 u38 38) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u103 Z2832 103),Z6769,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z382,Z4132,(R Z7747 u64 64),Z382⟩,⟨Z1342,(R (R (R Z4970 u38 38) u76 76) u102 102),Z1342,Z1342⟩,⟨(R u108 Z2175 108),(R (R Z5724 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3089 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4347,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5148 u38 38) u102 102),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2359 109),Z6204,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3428,Z7259,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R (R Z7441 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R (R Z4619 u38 38) u102 102),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1657 u80 80),(R Z5363 u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),Z6520,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,(R Z3976 u76 76),(R Z7587 u64 64),Z275⟩,⟨Z1181,(R (R Z4869 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u109 Z1917 109),(R (R Z5553 u38 38) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),Z6793,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4203,Z7833,(R u1 Z420 1)⟩,⟨Z1368,(R (R (R Z5003 u38 38) u76 76) u102 102),Z1368,Z1368⟩,⟨(R u108 Z2219 108),(R (R Z5810 u38 38) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3211,Z7062,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4394,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5202 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6300 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3488,(R (R Z7305 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R (R Z7464 u16 16) u80 80),Z88⟩,⟨(R Z1015 u24 24),(R Z4738 u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1760 u102 102),(R Z5403 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),Z6588,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z305,(R Z4055 u76 76),(R Z7641 u24 24),Z305⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4915 u76 76),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2026 103),Z5603,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2999,(R Z6823 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨Z1396,Z5060,Z1396,Z1396⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5988,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3297 124),(R Z7107 u24 24),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4448,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5241,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u108 Z2478 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3538,Z7348,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z7495,(R u65 Z126 65)⟩,⟨(R Z1117 u24 24),Z4772,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6688 u64 64),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4085 u38 38) u76 76) u102 102),(R (R Z7684 u24 24) u64 64),(R u103 Z341 103)⟩,⟨Z1307,(R (R Z4946 u76 76) u84 84),Z1307,Z1307⟩,⟨Z2107,Z5665,Z2107,Z2107⟩,⟨(R u124 Z3031 124),(R Z6855 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z522,(R (R (R Z4277 u38 38) u84 84) u102 102),Z522,Z522⟩,⟨Z1415,(R (R Z5106 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u109 Z2319 109),Z6068,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7194 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R Z5279 u38 38) u102 102),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6384,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3587,(R (R Z7401 u16 16) u80 80),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3647,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z27 65)⟩,⟨Z941,(R (R Z4593 u38 38) u102 102),Z941,Z941⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5342 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6456 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R Z7556 u64 64),(R u1 Z195 1)⟩,⟨Z1160,Z4827,Z1160,Z1160⟩,⟨Z1857,Z5525,Z1857,Z1857⟩,⟨(R u56 Z2843 56),(R Z6778 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z391,Z4152,Z7774,Z391⟩,⟨Z1348,(R Z4978 u76 76),Z1348,Z1348⟩,⟨Z2179,Z5738,Z2179,Z2179⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z564,Z4352,Z564,Z564⟩,⟨(R u29 Z1473 29),(R (R Z5159 u38 38) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6224,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3451,(R Z7286 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7445 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z991,Z4670,Z991,Z991⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5368 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z4012,Z7607,Z285⟩,⟨Z1193,Z4884,Z1193,Z1193⟩,⟨(R u103 Z2008 103),Z5567,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2942,Z6801,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R Z7845 u64 64),(R u65 Z441 65)⟩,⟨Z1375,(R Z5011 u76 76),Z1375,Z1375⟩,⟨(R u108 Z2224 108),Z5956,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7074 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4402,Z671,Z671⟩,⟨(R u93 Z1495 93),Z5211,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3500,Z7310,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3765,(R (R Z7477 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R Z4745 u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R Z2652 u60 60),(R Z6600 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z317,(R Z4062 u76 76),(R Z7647 u24 24),Z317⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4924 u76 76),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨Z3016,Z6831,Z3016,Z3016⟩⟩,⟨⟨Z503,Z4250,Z503,Z503⟩,⟨Z1403,Z5067,Z1403,Z1403⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩,⟨⟨Z767,Z4452,Z767,Z767⟩,⟨(R u93 Z1529 93),(R (R Z5249 u38 38) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3563,Z7356,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R Z7506 u24 24),(R u65 Z130 65)⟩,⟨Z1122,Z4779,Z1122,Z1122⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6736 u24 24),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4095 u76 76),Z7692,(R u103 Z346 103)⟩,⟨Z1317,(R Z4953 u76 76),Z1317,Z1317⟩,⟨(R u109 Z2122 109),(R (R Z5675 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3038,Z6869,Z3038,Z3038⟩⟩,⟨⟨Z535,(R Z4294 u84 84),Z535,Z535⟩,⟨Z1421,Z5116,Z1421,Z1421⟩,⟨(R u109 Z2323 109),Z6092,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,(R (R Z7200 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z895,Z4510,Z895,Z895⟩,⟨(R u93 Z1580 93),Z5297,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),(R Z6400 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,(R (R Z7406 u16 16) u80 80),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u1 Z14 1)⟩,⟨Z907,(R (R Z4519 u38 38) u102 102),Z907,Z907⟩,⟨(R u93 Z1591 93),(R Z5321 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩⟩,⟨⟨Z161,Z3852,Z7516,Z161⟩,⟨Z1135,(R Z4788 u84 84),Z1135,Z1135⟩,⟨Z1834,(R (R Z5476 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u56 Z2796 56),Z6755,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z360,(R Z4104 u76 76),(R Z7711 u64 64),Z360⟩,⟨Z1328,(R Z4959 u76 76),Z1328,Z1328⟩,⟨(R Z2158 u44 44),Z5697,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6880 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨(R Z1435 u60 60),(R (R Z5129 u38 38) u102 102),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2330 45),Z6136,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,(R Z7227 u24 24),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z32 65)⟩,⟨Z958,(R (R Z4598 u38 38) u102 102),Z958,Z958⟩,⟨Z1645,(R Z5351 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z3881,(R Z7573 u24 24),Z244⟩,⟨(R Z1171 u24 24),(R (R Z4840 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u108 Z1862 108),Z5535,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z6783 u16 16) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z4172,Z7806,(R Z401 u80 80)⟩,⟨Z1355,(R Z4985 u76 76),Z1355,Z1355⟩,⟨Z2205,(R (R Z5756 u38 38) u102 102),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6953,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4376,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1484 93),Z5178,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R Z6248 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3458,(R (R Z7297 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R (R Z7453 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z999,Z4706,Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5381 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6560,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4028,(R Z7622 u64 64),(R Z296 u102 102)⟩,⟨Z1199,(R Z4906 u76 76),Z1199,Z1199⟩,⟨(R u103 Z2015 103),Z5587,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2964 62),Z6812,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨Z1384,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1384,Z1384⟩,⟨(R u108 Z2269 108),(R (R Z5972 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3255,Z7085,Z3255,Z3255⟩⟩,⟨⟨(R Z718 u80 80),Z4423,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),Z5228,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6314 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3512,Z7321,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4755,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1791 u39 39),Z5437,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2713 113),(R Z6628 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4072 u76 76),(R Z7665 u24 24),(R u103 Z330 103)⟩,⟨Z1278,(R Z4936 u76 76),Z1278,Z1278⟩,⟨(R u103 Z2061 103),Z5638,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z3022 u60 60),Z6840,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4258 u84 84),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1408,(R Z5078 u84 84),Z1408,Z1408⟩,⟨(R (R u45 Z2312 45) u61 61),Z6024,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,Z7180,Z3323,Z3323⟩⟩,⟨⟨Z776,Z4471,Z776,Z776⟩,⟨Z1553,(R (R Z5259 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2505 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,(R Z7376 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R Z7419 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z929,Z4531,Z929,Z929⟩,⟨(R u93 Z1595 93),(R Z5330 u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),Z6432,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,Z3857,Z7525,Z174⟩,⟨Z1142,(R Z4794 u84 84),Z1142,Z1142⟩,⟨(R u108 Z1846 108),Z5494,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2828,(R Z6763 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4123,Z7735,(R (R Z378 u16 16) u24 24)⟩,⟨Z1335,(R Z4966 u76 76),Z1335,Z1335⟩,⟨Z2170,(R (R Z5718 u38 38) u102 102),Z2170,Z2170⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6918,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z557,(R (R Z4335 u38 38) u102 102),Z557,Z557⟩,⟨(R u124 Z1443 124),Z5142,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z6180,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3399,Z7249,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3699,(R (R Z7438 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z979,(R (R Z4604 u38 38) u102 102),Z979,Z979⟩,⟨Z1654,(R Z5356 u84 84),Z1654,Z1654⟩,⟨Z2575,Z6512,Z2575,Z2575⟩⟩,⟨⟨Z261,Z3885,Z7580,Z261⟩,⟨Z1177,(R (R Z4850 u38 38) u102 102),Z1177,Z1177⟩,⟨Z1871,Z5546,Z1871,Z1871⟩,⟨(R u49 Z2907 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4194,(R Z7811 u64 64),(R Z405 u80 80)⟩,⟨Z1359,(R Z4996 u76 76),Z1359,Z1359⟩,⟨(R Z2212 u44 44),(R (R Z5801 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7054,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4386 u38 38) u102 102),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5198 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3464,(R (R Z7302 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨Z1009,(R (R Z4735 u76 76) u84 84),Z1009,Z1009⟩,⟨Z1736,(R (R (R Z5389 u38 38) u84 84) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z6572,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z4046,(R Z7637 u24 24),Z300⟩,⟨Z1235,(R Z4910 u76 76),Z1235,Z1235⟩,⟨(R u103 Z2022 103),(R (R Z5599 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2987 124),(R Z6819 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z472,(R (R Z4220 u38 38) u102 102),Z472,Z472⟩,⟨Z1392,(R Z5042 u76 76),Z1392,Z1392⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5980,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3261,Z7093,Z3261,Z3261⟩⟩,⟨⟨Z722,Z4428,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5235,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2472 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3528,(R (R Z7342 u24 24) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R Z7489 u24 24),(R u65 Z117 65)⟩,⟨Z1101,Z4767,Z1101,Z1101⟩,⟨(R u103 Z1809 103),Z5449,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6668,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4079 u76 76),(R Z7679 u24 24),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),(R (R Z4941 u76 76) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5657,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3028 124),Z6848,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z516,(R Z4270 u84 84),Z516,Z516⟩,⟨Z1412,(R (R Z5093 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R (R Z7191 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4486,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5268 u38 38) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6360,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3581,(R (R Z7398 u16 16) u80 80),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R Z4555 u38 38) u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5339 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),Z6444,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3873,Z7552,(R (R Z191 u76 76) u84 84)⟩,⟨Z1146,Z4815,Z1146,Z1146⟩,⟨(R u108 Z1853 108),Z5516,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u103 Z2833 103),Z6770,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z383,Z4136,Z7754,Z383⟩,⟨Z1344,(R Z4972 u76 76),Z1344,Z1344⟩,⟨(R u108 Z2176 108),Z5732,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4349,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),Z5150,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2362 109),Z6212,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3430,Z7266,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R (R Z7442 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),(R (R Z4620 u38 38) u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1658 u80 80),(R (R (R Z5364 u38 38) u84 84) u102 102),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z3983,Z7589,Z276⟩,⟨Z1183,(R (R Z4870 u38 38) u102 102),Z1183,Z1183⟩,⟨(R u103 Z2004 103),(R (R Z5554 u38 38) u102 102),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2928 113),(R Z6794 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4204,Z7834,(R u1 Z421 1)⟩,⟨Z1369,(R Z5005 u76 76),Z1369,Z1369⟩,⟨(R u108 Z2220 108),Z5838,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7068 u16 16) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4398,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5203 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3489,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R (R Z7465 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1042,(R Z4739 u76 76),Z1042,Z1042⟩,⟨(R Z1761 u102 102),(R Z5411 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z306,(R Z4056 u76 76),(R (R Z7642 u24 24) u64 64),Z306⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4916 u76 76),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2027 103),Z5607,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3011,(R (R Z6828 u24 24) u64 64),Z3011,Z3011⟩⟩,⟨⟨Z491,Z4232,Z491,Z491⟩,⟨Z1400,Z5061,Z1400,Z1400⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5992,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3300,(R Z7112 u24 24),Z3300,Z3300⟩⟩,⟨⟨(R Z747 u16 16),Z4449,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5242,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2485 u80 80),(R (R Z6334 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3540,Z7349,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7496,(R u65 Z127 65)⟩,⟨(R Z1118 u24 24),Z4774,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6700 u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4086 u38 38) u76 76) u102 102),Z7688,(R u103 Z342 103)⟩,⟨Z1309,(R (R Z4947 u76 76) u84 84),Z1309,Z1309⟩,⟨(R u109 Z2110 109),Z5666,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3032 124),Z6857,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z525,(R (R (R Z4278 u38 38) u84 84) u102 102),Z525,Z525⟩,⟨Z1416,Z5108,Z1416,Z1416⟩,⟨(R u109 Z2320 109),Z6072,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z7196 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4493,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R Z5280 u38 38) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R (R Z7402 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3649,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z28 65)⟩,⟨Z944,(R (R Z4594 u38 38) u102 102),Z944,Z944⟩,⟨Z1637,(R (R (R Z5343 u38 38) u84 84) u102 102),Z1637,Z1637⟩,⟨(R u113 Z2551 113),(R Z6460 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R Z7560 u64 64),(R u1 Z207 1)⟩,⟨Z1161,(R (R Z4829 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u108 Z1858 108),Z5527,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2846 56),(R (R Z6779 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z392,(R (R Z4154 u38 38) u102 102),(R Z7775 u64 64),Z392⟩,⟨Z1349,(R Z4979 u76 76),Z1349,Z1349⟩,⟨Z2180,Z5742,Z2180,Z2180⟩,⟨(R u124 Z3096 124),Z6946,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z567,Z4366,Z567,Z567⟩,⟨(R u29 Z1474 29),(R (R Z5160 u38 38) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),(R Z6232 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R (R Z7293 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R Z7447 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z992,Z4675,Z992,Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5373 u38 38) u84 84) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),Z6540,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,(R (R Z4013 u38 38) u102 102),Z7609,Z287⟩,⟨Z1195,Z4888,Z1195,Z1195⟩,⟨(R u103 Z2009 103),Z5571,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2946,(R Z6805 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R Z7847 u64 64),(R u65 Z446 65)⟩,⟨Z1380,(R (R (R Z5012 u38 38) u76 76) u102 102),Z1380,Z1380⟩,⟨(R u108 Z2225 108),Z5960,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3237 u61 61),(R (R Z7080 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z694 u16 16),Z4404,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5213 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6309 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3501,Z7311,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z1065,(R Z4746 u76 76),Z1065,Z1065⟩,⟨(R Z1786 u39 39),Z5425,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2662 124),Z6608,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4066 u76 76),(R (R Z7651 u24 24) u64 64),(R Z322 u39 39)⟩,⟨Z1254,(R Z4926 u76 76),Z1254,Z1254⟩,⟨(R u56 Z2047 56),(R (R Z5618 u38 38) u102 102),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,Z6833,Z3018,Z3018⟩⟩,⟨⟨Z504,Z4251,Z504,Z504⟩,⟨Z1404,Z5068,Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z6008,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3318,Z7158,Z3318,Z3318⟩⟩,⟨⟨(R Z771 u80 80),Z4466,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5252,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3566,Z7357,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3845,(R Z7507 u24 24),Z141⟩,⟨Z1124,Z4783,Z1124,Z1124⟩,⟨Z1825,Z5468,Z1825,Z1825⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6743,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z347,(R Z4099 u76 76),Z7697,Z347⟩,⟨Z1321,(R Z4954 u76 76),Z1321,Z1321⟩,⟨Z2133,(R (R Z5679 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3043,(R Z6873 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z536,(R Z4296 u84 84),Z536,Z536⟩,⟨Z1424,Z5117,Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R Z6100 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3372,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z896,Z4511,Z896,Z896⟩,⟨(R u93 Z1581 93),Z5298,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),(R Z6401 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R (R Z7407 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30705 ok30705)
