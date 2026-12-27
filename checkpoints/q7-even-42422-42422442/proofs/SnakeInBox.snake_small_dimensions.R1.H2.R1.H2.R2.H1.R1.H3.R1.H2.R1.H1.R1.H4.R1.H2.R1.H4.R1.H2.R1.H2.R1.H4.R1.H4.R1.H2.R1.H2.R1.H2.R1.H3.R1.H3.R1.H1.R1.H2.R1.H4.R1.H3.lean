import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s31121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 1099008067020685416) (lf 57349)) (node (lf 1286173) (lf 1144019866924638272) (lf 1286173) (lf 1286173)) (node (lf 499765) (lf 954873077803057192) (lf 499765) (lf 499765)) (node (lf 15101305041) (lf 1062939681140015112) (lf 15101305041) (lf 15101305041))) (node (node (lf 40133852274697) (lf 711647910458277904) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 7084324422609508073488) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 9371954901322555981888) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449960523) (lf 108861583835156) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480971) (lf 819740898585133084) (lf 10671480971) (lf 10671480971)) (node (lf 3288702993) (lf 8264952076524132401176) (lf 3288702993) (lf 3288702993)) (node (lf 16040681671) (lf 738675561106538518) (lf 16040681671) (lf 16040681671)) (node (lf 2023657) (lf 127554489745446) (lf 2023657) (lf 2023657))) (node (node (lf 117110136348821) (lf 139651063988264) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505322647) (lf 9371909845535072895004) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 140749300785200) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211543) (lf 6789194543922755797030) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 855771350710796430) (lf 1144030862041055299) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 7896026213243641315372) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515))) (node (node (lf 7379382255801213173892) (lf 963877532305375248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417387) (lf 7822284257551779889168) (lf 1417387) (lf 1417387)) (node (lf 44535120437257) (lf 882790748243132424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958123) (lf 7674737328758622568468) (lf 1958123) (lf 1958123))) (node (node (lf 82209907429028706310520840) (lf 1144021518205829148) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 663569) (lf 13288128539) (lf 663569) (lf 663569)) (node (lf 3113076) (lf 15839199288) (lf 3113076) (lf 3113076))) (node (node (lf 84023517546404981246148614) (lf 1144008874291871788) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8264916051025648255006) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101141145) (lf 140750642962500) (lf 15101141145) (lf 15101141145)) (node (lf 3178789) (lf 1062977066549182502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 7084234350616960499728) (lf 29140078338053) (lf 29140078338053)) (node (lf 1441187619047669808) (lf 8264961099116549947444) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241477) (lf 1062977064535916552) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 810737553325326360) (lf 3020038157) (lf 3020038157)) (node (lf 130304812916909) (lf 7895909108658213191704) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 738675560435449868) (lf 128106595147913) (lf 128106595147913)) (node (lf 9224480056519836713138) (lf 135249997512726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936845489248256136) (lf 900827138461597726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 99517816152213) (lf 954848888546983964) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 2097307) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304358772929) (lf 17181491270) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6715326495144419672198) (lf 1008905283517022260) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 7896071241543333707806) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 17181925612) (lf 1728715) (lf 1728715)) (node (lf 3473717) (lf 1153029269094957112) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (node (lf 10847144904496058220550) (lf 6715326490739862650896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 680003) (lf 9371810780636921724982) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 134149814779916) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907479523460) (lf 1008913529116033048) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040419495) (lf 864774695634141208) (lf 16040419495) (lf 16040419495)) (node (lf 1663115) (lf 1044920335231418382) (lf 1663115) (lf 1663115)) (node (lf 17114783987) (lf 1062977065475440662) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004465157) (lf 100066497314856) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 882796796832153638) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178761) (lf 17181884534) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1008913531129298998) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 1144008871808172072) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 7305586267904576503816) (lf 17114603743) (lf 17114603743)) (node (lf 3522881) (lf 1153049061109858372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 963880277192015939) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 1144030862041055272) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877))) (node (node (lf 79791760533807327459983364) (lf 774698305241579536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 7084360451406527102992) (lf 31338833158153) (lf 31338833158153)) (node (lf 118210990497927) (lf 9371909876321398472788) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 134150351650836) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302671) (lf 900805692213452828) (lf 1302671) (lf 1302671)) (node (lf 4362477585) (lf 7896026202248525037592) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065159878) (lf 1044920335768289302) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2105589) (lf 101166881374256) (lf 2105589) (lf 2105589))) (node (node (lf 7822230218758660702340) (lf 864785697394393132) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 864777994169024542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761493) (lf 1044936279022436408) (lf 1761493) (lf 1761493)) (node (lf 3424537) (lf 1153018272770555942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1144031964036055126) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 7822284272944942678060) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851))) (node (node (lf 900803498022609028) (lf 1144003925214478352) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1925291) (lf 7822320286348798918672) (lf 1925291) (lf 1925291)) (node (lf 12101424440460528091144) (lf 1130517864806744072) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7449944145) (lf 1062977065341222932) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724190736521) (lf 774706001822973982) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 6715326497336932417564) (lf 1482805) (lf 1482805)) (node (lf 6510223377) (lf 16846028880) (lf 6510223377) (lf 6510223377)) (node (lf 25502318652) (lf 108864805060676) (lf 25502318652) (lf 25502318652))) (node (node (lf 87421443301511) (lf 819754092724666420) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511025036863824265240) (lf 7822230222052832739358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 778323) (lf 138004548599878) (lf 778323) (lf 778323)) (node (lf 3211559) (lf 1153022671488221232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 9371630615761105649680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557171377) (lf 7896071253637961613364) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 140753327161352) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 819738699561877528) (lf 86321394720907) (lf 86321394720907)) (node (lf 6936768500368374268044) (lf 6346391613663047041048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 891797947766325260) (lf 15638012101) (lf 15638012101)) (node (lf 7852433461) (lf 1153018271696814102) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 963877533244899358) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 6715389547731715719196) (lf 134702591025317) (lf 134702591025317)) (node (lf 1531287650685304900) (lf 828752501791981604) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3187075) (lf 17181573200) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900678) (lf 1144013269854871604) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 7896161313535881281566) (lf 516147) (lf 516147)) (node (lf 9224371956932425629850) (lf 81372987424776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424567) (lf 1062963873617412152) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 8264852992934283558928) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 140753327194124) (lf 16040911047) (lf 16040911047))) (node (node (lf 1215980696489771014) (lf 734173611149213724) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 855780697633505422) (lf 1143997876691861528) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 182524299526212) (lf 10403086356) (lf 182524299526212) (lf 182524299526212)) (node (lf 17114783959) (lf 96768029491236) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516071190675) (lf 109955995164712) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 9371765730346996776988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 138004548337702) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 1062940782530707492) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 900827140743299136) (lf 12416393367) (lf 12416393367)) (node (lf 2056371) (lf 954862082686615592) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 90169080578056) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 9076734941847163109446) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 990895282651873420) (lf 1144024264971190339) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 7084360466799689891884) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 6789194527430081380360) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605869320014209028) (lf 864780748316999696) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 9371756716550672252944) (lf 57728186064937) (lf 57728186064937)) (node (lf 1646665) (lf 10402988040) (lf 1646665) (lf 1646665)) (node (lf 130307833233580) (lf 6789149498030877360148) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898509) (lf 963859940924637212) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751766673) (lf 7822284261949826400280) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065127054) (lf 16845684774) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105577) (lf 127555160834096) (lf 2105577) (lf 2105577))) (node (node (lf 17044108140563) (lf 900827139401121836) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 1008893184392364062) (lf 1515577) (lf 1515577)) (node (lf 1761481) (lf 891820483057057819) (lf 1761481) (lf 1761481)) (node (lf 3473693) (lf 9002839861568947552294) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 1564831) (lf 8265042159511796252716) (lf 1564831) (lf 1564831)) (node (lf 7852597349) (lf 1153029265873731592) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 702645109250031640) (lf 11476770955) (lf 11476770955)) (node (lf 11068316686594672508964) (lf 8265105194513416765456) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 13490512069) (lf 1071941932593037320) (lf 13490512069) (lf 13490512069)) (node (lf 202317522337872) (lf 90170020102166) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114908697059465) (lf 878300893987373086) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 1933467) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884494345342271550) (lf 134153572876356) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 118209782161559) (lf 878307492533633076) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 7084369466302363254814) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 140750776483867) (lf 1827037) (lf 1827037)) (node (lf 3457321) (lf 1062977067220271152) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 810742502000967812) (lf 6641530507245635469328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9445602264933595545776) (lf 8265096207105371308084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 91268860657676) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 878307490654584856) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 7379409281792660979736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027399305) (lf 1098963530625744908) (lf 14027399305) (lf 14027399305)) (node (lf 16443416757) (lf 1062950677195980822) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161207443) (lf 1144001175226966046) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 7895981168451274506268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916741) (lf 1044925283906158628) (lf 14295916741) (lf 14295916741)) (node (lf 3260675) (lf 17181769832) (lf 3260675) (lf 3260675))) (node (node (lf 31337759301653) (lf 900819985864613942) (lf 31337759301653) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 9371909846634584522782) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (node (lf 3277113) (lf 1153052358839484472) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 864770297587630096) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 7896107289032050409536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1062977064938569742) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 85766403588124) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176731336846) (lf 7379472332187444281368) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 182524299477004) (lf 882790749048438804) (lf 182524299477004) (lf 182524299477004)) (node (lf 140204310192311) (lf 127554355527716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86321931657349) (lf 117658683621416) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104419007622332438) (lf 828759098861748272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 1062946280088928292) (lf 3260687) (lf 3260687))) (node (node (lf 828746454143238280) (lf 963875879145439267) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 900819985864507432) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 140753327669318) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 10551960965571011592206) (lf 1008922875703066708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1153018270757289992) (lf 1876131) (lf 1876131))) (node (node (lf 110510650499205) (lf 954852740864573456) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 7896026197850478526480) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 792718755695558664) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 9002839851673342902292) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 1008892084880957468) (lf 26939175837705) (lf 26939175837705)) (node (lf 3557187603) (lf 8265042148516679974936) (lf 3557187603) (lf 3557187603)) (node (lf 663625) (lf 16845832248) (lf 663625) (lf 663625)) (node (lf 1153056760913526968) (lf 107764488110136) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 30238650327059) (lf 1008900880973791267) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 7084324430306089467934) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101239449) (lf 138004548583492) (lf 15101239449) (lf 15101239449)) (node (lf 3408159) (lf 8560226090190170095654) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 684626310882066448) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 8265105209906579554348) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852564517) (lf 1153030365385375752) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 83567380332568) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 6641530511643681980440) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035271) (lf 698139315498287116) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 114359276273686) (lf 7986913395) (lf 7986913395))) (node (node (lf 114910844559497) (lf 864780749256523806) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568025196665124454420) (lf 810733698323644444) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916691) (lf 16375832692) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099197104318) (lf 127556637229126) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100615985488007) (lf 954862087988478004) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 8264961087021922041886) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 138004548878440) (lf 1827027) (lf 1827027)) (node (lf 3440941) (lf 140753327489072) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 8264843985735028801552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901296) (lf 7379562420672666271798) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 108861046964236) (lf 7449927751) (lf 7449927751))) (node (node (lf 702640716170477700) (lf 954852741401444376) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243175) (lf 9371657641756916432920) (lf 12819243175) (lf 12819243175)) (node (lf 1663051) (lf 738675560569667598) (lf 1663051) (lf 1663051)) (node (lf 69826975031351) (lf 1062957274265845782) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801122323) (lf 98959536488483) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295802005) (lf 140748495478820) (lf 14295802005) (lf 14295802005)) (node (lf 3449251) (lf 2097388) (lf 3449251) (lf 3449251))) (node (node (lf 1261021641035644936) (lf 963870386754863158) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548443) (lf 900814488306286632) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 9002677715489687502856) (lf 8523604055) (lf 8523604055)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 734172510832263184) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 1008885487810969616) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 8265096213702441074752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282128667113555558440) (lf 90169885884436) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956871) (lf 878296495806578716) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 9371720692151699734552) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040730823) (lf 1071941933398343700) (lf 16040730823) (lf 16040730823)) (node (lf 2023669) (lf 17181212708) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 123156241842216) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038151) (lf 936845489918836784) (lf 14967038151) (lf 14967038151)) (node (lf 3358995) (lf 1153022670682914852) (lf 3358995) (lf 3358995))) (node (node (lf 1286299) (lf 1008911876090257472) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 954868679756480552) (lf 4362575901) (lf 4362575901)) (node (lf 193520556818512) (lf 15838806024) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424585) (lf 1071986467645800528) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 140753327947880) (lf 90117)) (node (lf 10478020865789331144716) (lf 1144021520621748288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094009373) (lf 963880277192015912) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 1153011673687425032) (lf 17248821469) (lf 17248821469))) (node (node (lf 40134926016521) (lf 89619861667856) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 7895981161854204739600) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 114359142055956) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171595) (lf 864780749122306076) (lf 1171595) (lf 1171595)) (node (lf 35737416572945) (lf 9371756720948718764056) (lf 35737416572945) (lf 35737416572945)) (node (lf 13624729743) (lf 792718756635082774) (lf 13624729743) (lf 13624729743)) (node (lf 16577798329) (lf 15839051814) (lf 16577798329) (lf 16577798329))) (node (node (lf 6641530511650192507012) (lf 810742501865848876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 9371954881531346681884) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 140754334122032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 7674638259462424887334) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 999886538786652302) (lf 1144030866671910996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 8264961094718503436332) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1062950676256456712) (lf 1990891) (lf 1990891))) (node (node (lf 900799099506311300) (lf 1008885487810928656) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234443) (lf 7896071233846752313360) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 891797947497889800) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718439) (lf 8560181044298291658772) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750796) (lf 89620801191966) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 711654505716105244) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 13288824902) (lf 6510223433) (lf 6510223433)) (node (lf 25502318652) (lf 130854232637496) (lf 25502318652) (lf 25502318652))) (node (node (lf 87421443301523) (lf 1144008871808360492) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 9371720695450234617886) (lf 31339638497305) (lf 31339638497305)) (node (lf 1843353) (lf 936857584546742342) (lf 1843353) (lf 1843353)) (node (lf 3195173) (lf 7674674293757002055728) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 7822104113566684741648) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187618913452080) (lf 9371765743541136310324) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638241445) (lf 1153049057083326472) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946263557) (lf 810731500307120152) (lf 1946263557) (lf 1946263557)) (node (lf 130304007577741) (lf 8264843990133075312664) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 747682759690207244) (lf 14027399365) (lf 14027399365)) (node (lf 2007157) (lf 17181098006) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248239752) (lf 954852741804097566) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 103916265447589) (lf 1008892084880736284) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 2097403) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 127557308317776) (lf 17248821441) (lf 17248821441))) (node (node (lf 7895918115861830975622) (lf 1008905279020490804) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 8265006123018195828766) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1099009161364930670) (lf 1728667) (lf 1728667)) (node (lf 3522869) (lf 7674737348549831868472) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 7084261372214724771856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8265042165009354391606) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 135249326424076) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 1144003925751349272) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 900803493189976088) (lf 16040419471) (lf 16040419471)) (node (lf 5436432453) (lf 1071941932995690510) (lf 5436432453) (lf 5436432453)) (node (lf 16577880279) (lf 1153049058022850582) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 105564055535656) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258007) (lf 7379517370382741323804) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002017000365523092) (lf 891803996086911014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211529) (lf 6494001601647080685604) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 1144014371850010678) (lf 10268893333) (lf 10268893333)) (node (lf 2056383) (lf 819754091852234792) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 7674521149379438624776) (lf 15101321375) (lf 15101321375)) (node (lf 3547567) (lf 140753327652932) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 846763051944411276) (lf 963880284506996808) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 1008923970718318632) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183))) (node (node (lf 79791760605864921497911300) (lf 810737552788455440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 7822230214356251344912) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503909063) (lf 9371954912317672259668) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 135249863294996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8264961083723387158552) (lf 12953460909) (lf 12953460909)) (node (lf 999913480043151502) (lf 11007123492) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007273) (lf 107763951239216) (lf 2007273) (lf 2007273))) (node (node (lf 7822230220957683957892) (lf 864785690951942188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 900806791724859422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430150809) (lf 1130531062167699512) (lf 14430150809) (lf 14430150809)) (node (lf 3375389) (lf 7674674288259443916838) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1144031961552699459) (lf 1335331) (lf 1335331)) (node (lf 1564855) (lf 7896071249239915102252) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 1143993478645571600) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 8265042144118633463824) (lf 1417261) (lf 1417261)) (node (lf 12101532530700077023240) (lf 1044920334828765192) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449944113) (lf 9003056024455457079316) (lf 7449944113) (lf 7449944113))) (node (node (lf 97316511015053) (lf 878296495940796446) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325255864371) (lf 7084261378811794538524) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 15570526312) (lf 15101206729) (lf 15101206729)) (node (lf 2089087) (lf 114362363281476) (lf 2089087) (lf 2089087))) (node (node (lf 100615985504407) (lf 878301994975412276) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 7896017198347805163550) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1071965573368102982) (lf 778315) (lf 778315)) (node (lf 3227943) (lf 1062957276010676272) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 5829873768000938803216) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728433) (lf 8265006135112823734324) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 864774695634100248) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 6641539518842936737816) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 936833944040112140) (lf 13490495625) (lf 13490495625)) (node (lf 13724904574675183108148) (lf 7231952421693516349462) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12013707411) (lf 1008893184392585246) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 7084324429206577840156) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 882795697320525860) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 15839592552) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 1144021519816441908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 8265096195010743402526) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3506487) (lf 1062977067757142072) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 9371657637358869921808) (lf 15503515783) (lf 15503515783)) (node (lf 5704851525) (lf 9371909859828724056118) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 90169483231246) (lf 16040911015) (lf 16040911015))) (node (node (lf 1215988393138315274) (lf 711654507528044572) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 1071961176731369638) (lf 6641602569237720039448) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1495239061718728716) (lf 16845537300) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 17114783927) (lf 101166076067876) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108257235091) (lf 109964249595944) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104703966975552176150) (lf 7379562406379015110684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248672326) (lf 1071947981182058534) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 1153012775078117412) (lf 3162383) (lf 3162383))) (node (node (lf 10268876937) (lf 954868685058244672) (lf 10268876937) (lf 10268876937)) (node (lf 1400987) (lf 1008905279020367912) (lf 1400987) (lf 1400987)) (node (lf 2089183) (lf 91268592222216) (lf 2089183) (lf 2089183)) (node (lf 3211591) (lf 1153035867104346182) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 1144024269602144328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 7379508371979579588652) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 8560081958509419560968) (lf 1925349) (lf 1925349))) (node (node (lf 84122371432583) (lf 878307490117713936) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128457) (lf 7084369458605781860368) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120453701) (lf 16845438984) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906717868) (lf 7674593213570546450452) (lf 15906717868) (lf 15906717868))) (node (node (lf 26939175854089) (lf 963856087936163868) (lf 26939175854089) (lf 26939175854089)) (node (lf 105564995944592) (lf 7896071238244798824472) (lf 105564995944592) (lf 105564995944592)) (node (lf 1071978770662473870) (lf 11812429872) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248886969) (lf 15839133744) (lf 17248886969) (lf 17248886969))) (node (node (lf 30238650343447) (lf 954857689941966892) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 1144001175226744862) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761433) (lf 891820488761327684) (lf 1761433) (lf 1761433)) (node (lf 3490077) (lf 1153022670817132582) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 1144037463741677664) (lf 417827) (lf 417827)) (node (lf 2089151) (lf 7896161321232462676012) (lf 2089151) (lf 2089151)) (node (lf 7047258181) (lf 7674737322161552801800) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 734173610880778264) (lf 13624254603) (lf 13624254603)) (node (lf 11068262641749675245580) (lf 9371909838938003128336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128106595147973) (lf 140747891343368) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317522337840) (lf 96767089967126) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 97316510998665) (lf 819744752982736926) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987297813) (lf 8264852999531353325596) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329702032) (lf 2056428) (lf 123159329702032) (lf 123159329702032)) (node (lf 141304358953199) (lf 135253084520516) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100615985488019) (lf 900818892459933748) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 7379517371482252951582) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 1044949473161969744) (lf 1810635) (lf 1810635)) (node (lf 3244331) (lf 9003056039848619868208) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049378) (lf 7084252365015470014480) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 8265105214304626065460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 96766418878476) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293082253) (lf 900809545872900120) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 7822131139562495524888) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 698140415144149006) (lf 128107132035209) (lf 128107132035209)) (node (lf 1103514964915290292) (lf 1153022669743390742) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 1144021518340046878) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 8264916049926136627228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 138004548321316) (lf 134704470319301) (lf 134704470319301)) (node (lf 3293443) (lf 15973843054) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 9371954882630858309662) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 7674512142180183867400) (lf 6510338135) (lf 6510338135)) (node (lf 3359035) (lf 7674737355146901635140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 98966985793588) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 900799095143464976) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276696404162) (lf 8265042170506912530496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841))) (node (node (lf 9731956875) (lf 107212853018652) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176328683662) (lf 7822194189957278826520) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 14027415751) (lf 891797948303196180) (lf 14027415751) (lf 14027415751)) (node (lf 9372058511608756486326) (lf 15839035428) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339658901) (lf 117653516083240) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957911) (lf 9371810766343270563868) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248573974) (lf 1130504673351368752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326223) (lf 1153018272636338212) (lf 3326223) (lf 3326223))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 1008906378532012072) (lf 1548349) (lf 1548349)) (node (lf 193520556818512) (lf 108860778528776) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342663) (lf 1062977069367754832) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399830) (lf 1008922871206674499) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 9371756731943835041836) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7231952413996934955016) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370117) (lf 963849490866135056) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251147) (lf 8264961079325340647440) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 1130500272620437512) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523735147) (lf 1153022669609173012) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361882121) (lf 1008913529384468508) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 8265096191712208519192) (lf 12282405043) (lf 12282405043)) (node (lf 5436416017) (lf 13153894427) (lf 5436416017) (lf 5436416017)) (node (lf 2089211) (lf 108863999754296) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371475) (lf 1008900885470511148) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 7379472335485979164702) (lf 35737953558553) (lf 35737953558553)) (node (lf 1745097) (lf 1071964473856475204) (lf 1745097) (lf 1745097)) (node (lf 3440927) (lf 1062963872409452582) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 6346364587667236257808) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779568176) (lf 9371909854331165917228) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 8560226073697495678984) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740152582155) (lf 107212584583192) (lf 24740152582155) (lf 24740152582155)) (node (lf 103915728511141) (lf 6715317487938654404632) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 698140415009931276) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662547) (lf 127553416003606) (lf 16443662547) (lf 16443662547))) (node (node (lf 792713258540826760) (lf 864777994370547742) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93091568025198314593222676) (lf 819740897712603164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 16846323828) (lf 16309215443) (lf 16309215443)) (node (lf 9408965512754617893054) (lf 15839313990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532423) (lf 954862082686738484) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 9371765731446508404766) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019)) (node (lf 3457325) (lf 7674728341350577111096) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 9371648630159615164432) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 7822284278442500816950) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 114358605185036) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 954846689523949592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637135) (lf 774702701744554008) (lf 11879637135) (lf 11879637135)) (node (lf 876619) (lf 792718756098211854) (lf 876619) (lf 876619)) (node (lf 65427854778423) (lf 8560226081394077073430) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 29139004497941) (lf 98966985670696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 140754334023716) (lf 16443416725) (lf 16443416725)) (node (lf 3482023) (lf 135255903092846) (lf 3482023) (lf 3482023))) (node (node (lf 1261038683667218452) (lf 963877534855512118) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2056381) (lf 954857684640038952) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1153002877594271752) (lf 6376054815) (lf 6376054815)) (node (lf 3440961) (lf 1062963874422718532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 702640711203520528) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 1143993478645350416) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276495052932) (lf 9371900858127027437632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257865) (lf 91269397528596) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671497359) (lf 810737553593761820) (lf 10671497359) (lf 10671497359)) (node (lf 3288703017) (lf 6715425574329711493144) (lf 3288703017) (lf 3288703017)) (node (lf 14027382927) (lf 10066550806) (lf 14027382927) (lf 14027382927)) (node (lf 17249001705) (lf 96768163708966) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136316053) (lf 123151745310760) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 9371846795140289593372) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650887) (lf 1044931880975925296) (lf 16577650887) (lf 16577650887)) (node (lf 3391763) (lf 1062977066414964772) (lf 3391763) (lf 3391763))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 532541) (lf 963875879145439272) (lf 532541) (lf 532541)) (node (lf 23623114832) (lf 134149546344456) (lf 23623114832) (lf 23623114832)) (node (lf 3457353) (lf 1099008065410072656) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 140753462198382) (lf 90119)) (node (lf 1279055281468424212) (lf 954873083104755784) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 499757) (lf 1008916274136809512) (lf 499757) (lf 499757)) (node (lf 17248821457) (lf 6494001586253917896712) (lf 17248821457) (lf 17248821457))) (node (node (lf 40134926082057) (lf 107212047712272) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 8264916043329066860560) (lf 26940786647049) (lf 26940786647049)) (node (lf 14430052551) (lf 9371954905720602493000) (lf 14430052551) (lf 14430052551)) (node (lf 15906726091) (lf 127553281785876) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 864776894858919964) (lf 10671480967) (lf 10671480967)) (node (lf 4362477609) (lf 7084369463003828371480) (lf 4362477609) (lf 4362477609)) (node (lf 14966907023) (lf 891797948437413910) (lf 14966907023) (lf 14966907023)) (node (lf 2023609) (lf 135251071254566) (lf 2023609) (lf 2023609))) (node (node (lf 7822122132367603810436) (lf 810742495423397932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 774706000279437342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 891813891691561016) (lf 15101255893) (lf 15101255893)) (node (lf 3375385) (lf 8560081975002093977638) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 1008923970718318659) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 9371765739143089799212) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 9002839845076273135624) (lf 1925315) (lf 1925315))) (node (node (lf 900803497552822404) (lf 1008885487811190800) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772000427) (lf 8265006115321614434320) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 1958119) (lf 8560226080294565445652) (lf 1958119) (lf 1958119))) (node (node (lf 10035389090457605750792) (lf 86865915215902) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308920467) (lf 6346391615862070296604) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 16845946950) (lf 53331750363153) (lf 53331750363153)) (node (lf 25502318652) (lf 135252279214136) (lf 25502318652) (lf 25502318652))) (node (node (lf 100615582834835) (lf 1144021519279570988) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 6715425577628246376478) (lf 35737953443865) (lf 35737953443865)) (node (lf 1646745) (lf 1130517868967493702) (lf 1646745) (lf 1646745)) (node (lf 3309861) (lf 8560118009296671146032) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 7895891089861657165840) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691389105) (lf 7379562419573154644020) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 1071986462813962248) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020005381) (lf 819738698689306648) (lf 3020005381) (lf 3020005381)) (node (lf 130304812884133) (lf 9371648634557661675544) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 792718755963994124) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852679253) (lf 7674593214670058078230) (lf 7852679253) (lf 7852679253))) (node (node (lf 1543675923) (lf 954849988058832926) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 1144000075715117084) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 747687708499165220) (lf 64327135158341) (lf 64327135158341)) (node (lf 141304291655872) (lf 15839395920) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 7896026205551489900690) (lf 1008913530995081268) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 9371810767442782191646) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 76974940848136) (lf 2056395) (lf 2056395)) (node (lf 3359031) (lf 1153030368606601272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 7822131135164449013776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 9371846809433940754486) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 17181016076) (lf 15638257863) (lf 15638257863))) (node (node (lf 17043571204103) (lf 1143997876692082712) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040583335) (lf 963853888912687128) (lf 16040583335) (lf 16040583335)) (node (lf 5033730061) (lf 1130534357884059662) (lf 5033730061) (lf 5033730061)) (node (lf 16577880247) (lf 140753327276054) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840614172431630340) (lf 107215269134376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 936839992360697894) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 6789149506826970382372) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1144014369366499382) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466539) (lf 864790088797028392) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031)) (node (lf 3195205) (lf 8560226107782356140102) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 990878240020267148) (lf 1008916274136809539) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1144031961552699432) (lf 12953559197) (lf 12953559197)) (node (lf 843811) (lf 1062940780651659272) (lf 843811) (lf 843811))) (node (node (lf 79791760605869319544422404) (lf 819744752043212816) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 7896017190651223769104) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036103) (lf 9371954913417183887446) (lf 14430036103) (lf 14430036103)) (node (lf 15906717924) (lf 17181081620) (lf 15906717924) (lf 15906717924))) (node (node (lf 9346855575561) (lf 954852741669879836) (lf 9346855575561) (lf 9346855575561)) (node (lf 11879686289) (lf 9371765728147973521432) (lf 11879686289) (lf 11879686289)) (node (lf 1071971074081079438) (lf 16845668388) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443580601) (lf 108863462883376) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957885309060) (lf 878307491996762156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 954849988058611742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843415) (lf 138004548485176) (lf 1843415) (lf 1843415)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 1144031966183538774) (lf 303139) (lf 303139)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 1597603) (lf 8560172030501967134728) (lf 1597603) (lf 1597603))) (node (node (lf 1006739467) (lf 1144021517400522768) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 8265096187314162008080) (lf 26941055131661) (lf 26941055131661)) (node (lf 12101532530700077006856) (lf 1130531058946473992) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449747505) (lf 140753327259668) (lf 7449747505) (lf 7449747505))) (node (node (lf 114908697059469) (lf 810737553727979550) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638464533) (lf 7379409283991684235292) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027399313) (lf 16846225512) (lf 14027399313) (lf 14027399313)) (node (lf 1720444884563509310) (lf 127556503011396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118208171548823) (lf 864790095440904244) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 8264952079822667284510) (lf 101717107974297) (lf 101717107974297)) (node (lf 680011) (lf 1098987171132375110) (lf 680011) (lf 680011)) (node (lf 3309863) (lf 1062958375522320432) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 702640709391581200) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 9371810779537410097204) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 6789077436038792790028) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049483) (lf 864780748853870616) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 6715326495137909162008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 1044920335097200652) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662517) (lf 7305739397988488773654) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 1008913529518686238) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 7379472334386467536924) (lf 134702322458773) (lf 134702322458773)) (node (lf 1531287650685304852) (lf 891802896575283236) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3219847) (lf 134155988795496) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 864791188510081078) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 9371900839435329765406) (lf 516123) (lf 516123)) (node (lf 15101304989) (lf 6789068426640514777096) (lf 15101304989) (lf 15101304989)) (node (lf 3178809) (lf 1153049060304551992) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981061849222) (lf 774698303698042896) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6778691653) (lf 9371954895824997842998) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 135249460641806) (lf 16577781959) (lf 16577781959))) (node (node (lf 1215988393138315270) (lf 878288799225069596) (lf 1215988393138315270) (lf 1215988393138315270)) (node (lf 1071953479747289230) (lf 6715389545532692463640) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 182524299526156) (lf 738675560972320788) (lf 182524299526156) (lf 182524299526156)) (node (lf 16577781943) (lf 107763145932836) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626131) (lf 116559171977256) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 7822284264148849655836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12617996332616565440534) (lf 140748629696550) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3211535) (lf 6789194542823244169252) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 954868679756505152) (lf 12416393365) (lf 12416393365)) (node (lf 2056363) (lf 1144013269854748712) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 96766150443016) (lf 1826975) (lf 1826975)) (node (lf 3227975) (lf 1062977068696666182) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 1302559) (lf 963886879429279828) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1062946278209880072) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 900799095143686160) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 7379517363785671557136) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 9002758786880050085908) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44531361898505) (lf 963877533110681628) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 8265006119719660945432) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 16845766704) (lf 1712209) (lf 1712209)) (node (lf 2105529) (lf 135251742343216) (lf 2105529) (lf 2105529))) (node (node (lf 47830836387863) (lf 954857684640227372) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 6641602572536254922782) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101239497) (lf 936856485035114564) (lf 15101239497) (lf 15101239497)) (node (lf 3522845) (lf 7674728331454972461094) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 5756068777307456864272) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 8265096202707324796972) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 8560181037701221892104) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 711652308504789016) (lf 11476787339) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 9371954874934276915216) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 110514274869385) (lf 140754333794312) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522141232) (lf 101165136543766) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 114908697043081) (lf 819741998096760862) (lf 114908697043081) (lf 114908697043081)) (node (lf 93089501971846011145191444) (lf 9371657643955939688476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 15973179502) (lf 5839167571) (lf 5839167571)) (node (lf 9445881521099734106302) (lf 17181474884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 118208171532435) (lf 900818886352986164) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 7822239229252087496734) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 1071971070926241872) (lf 2056413) (lf 2056413)) (node (lf 3375405) (lf 1071986465498316848) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1026915284114751620) (lf 7822122127965194256400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151792) (lf 9371909858729212428340) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274567) (lf 101164465455116) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 900803493190197272) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879669927) (lf 7895918115857467949080) (lf 11879669927) (lf 11879669927)) (node (lf 15638012041) (lf 10403037198) (lf 15638012041) (lf 15638012041)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 94568939094056) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 9371720694350722990108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1071946881670430756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 16376496244) (lf 3318163) (lf 3318163))) (node (node (lf 31337759285257) (lf 954863187500105782) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 810742494416699432) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 8559955857719852957704) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 734170311808974864) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 954842291477217296) (lf 57727112241189) (lf 57727112241189)) (node (lf 954873085387358340) (lf 9371846814931498893376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258153) (lf 7674521155976508391444) (lf 7047258153) (lf 7047258153))) (node (node (lf 9731956875) (lf 774708756574732316) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 7895981166252251250712) (lf 1450033) (lf 1450033)) (node (lf 14027415695) (lf 936833944576983060) (lf 14027415695) (lf 14027415695)) (node (lf 17249001717) (lf 134151425392676) (lf 17249001717) (lf 17249001717))) (node (node (lf 117108525703317) (lf 117660831105064) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 7822320292945868685340) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 882802294390292528) (lf 14430134471) (lf 14430134471)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297))) (node (node (lf 253979) (lf 963877535526600768) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1144014369366392872) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 114358336749576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375433) (lf 9076843033735778336848) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7084369473998944649260) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 7305739390291907379208) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 963859940119330832) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181017131) (lf 9371765723749927010320) (lf 7181017131) (lf 7181017131)) (node (lf 57729259986953) (lf 828747552714588168) (lf 57729259986953) (lf 57729259986953)) (node (lf 8523735143) (lf 7305793440084505690132) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398541) (lf 1144003926019784732) (lf 44533509398541) (lf 44533509398541)) (node (lf 12148170899) (lf 8265105198911463276568) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 13154607172) (lf 794705) (lf 794705)) (node (lf 2056435) (lf 114361557975096) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371463) (lf 1008900880973979692) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772715033) (lf 7822194193255813709854) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745049) (lf 1098986071620747332) (lf 1745049) (lf 1745049)) (node (lf 3490079) (lf 9002947947960004640806) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 6641512492847125954576) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 9371954890327439704108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 1062963870396186632) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 774708756306296856) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 7084252369413516525592) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 10403020812) (lf 15638012103) (lf 15638012103)) (node (lf 16577880275) (lf 15838920726) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638247921714299016) (lf 878307491057238046) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 864776894657396764) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 16510050422) (lf 14430134419) (lf 14430134419)) (node (lf 17249067233) (lf 134153707094086) (lf 17249067233) (lf 17249067233))) (node (node (lf 118209782210711) (lf 963869287243235380) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 7379562407478526738462) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 140754334580840) (lf 2056415) (lf 2056415)) (node (lf 3375413) (lf 8560172056890246201400) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 10846928731713944436742) (lf 6346391609265000529936) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 581699) (lf 7896071254737473241142) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 127552744914956) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907479523466) (lf 963853888912908312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040468647) (lf 810731499300388888) (lf 16040468647) (lf 16040468647)) (node (lf 614411) (lf 891797947900542990) (lf 614411) (lf 614411)) (node (lf 13798732086116386258998) (lf 1062963871335710742) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 46731190542357) (lf 98960543219752) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 792724804284579878) (lf 134705007206597) (lf 134705007206597)) (node (lf 3514795) (lf 135256305746036) (lf 3514795) (lf 3514795))) (node (node (lf 1261038683667218440) (lf 1008906383028650038) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1564851) (lf 963864884028997672) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 82472499068936) (lf 8523603999) (lf 8523603999)) (node (lf 3473729) (lf 1153035866970128452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13745036271623) (lf 878287698908119056) (lf 13745036271623) (lf 13745036271623)) (node (lf 31338833174537) (lf 6641602564839673528336) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630279) (lf 8265105220901695832128) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 101165002326036) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671497359) (lf 810733699330375708) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605713) (lf 7084360455804573614104) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845521) (lf 10403102742) (lf 16040845521) (lf 16040845521)) (node (lf 2105591) (lf 101166210285606) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 123158389325864) (lf 99516339626117) (lf 99516339626117)) (node (lf 100617327796375) (lf 8265096193911231774748) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430036119) (lf 1130531061630828592) (lf 14430036119) (lf 14430036119)) (node (lf 3277077) (lf 140753327390756) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 1144019866924613667) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 1008911876090232872) (lf 4094074925) (lf 4094074925)) (node (lf 15101321425) (lf 135249057988616) (lf 15101321425) (lf 15101321425)) (node (lf 3375437) (lf 140753327751248) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 140753864851572) (lf 77978150488493595035746308)) (node (lf 1279055281468424204) (lf 954873077803057219) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499741) (lf 1008922871206674472) (lf 499741) (lf 499741)) (node (lf 1153045214564942032) (lf 6789149491433807593480) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 79790579942186610048679940) (lf 774708755769425936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 9371720687753653223440) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 8265105231896812109908) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 15838904340) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171591) (lf 878307490923020316) (lf 1171591) (lf 1171591)) (node (lf 3288670225) (lf 7822239225953552613400) (lf 3288670225) (lf 3288670225)) (node (lf 16040648847) (lf 936833944711200790) (lf 16040648847) (lf 16040648847)) (node (lf 17248985321) (lf 17181229094) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309074) (lf 819749701120606252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 810734797835272222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 936849887965347896) (lf 14430150857) (lf 14430150857)) (node (lf 3408153) (lf 1062946280223146022) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 7379562415175108132908) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609030) (lf 1008913528579162128) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1400971) (lf 9371810759746200797200) (lf 1400971) (lf 1400971)) (node (lf 12101532530700077023300) (lf 936833943771676680) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2089199) (lf 1062963871201493012) (lf 2089199) (lf 2089199))) (node (node (lf 10035389090457605734408) (lf 107212987236382) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929043885775664726162) (lf 6641539521041959993372) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 13959913552) (lf 5436416017) (lf 5436416017)) (node (lf 3113020) (lf 17181376568) (lf 3113020) (lf 3113020))) (node (node (lf 118207768879251) (lf 819754099167117364) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617616424) (lf 7084360459103108497438) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1008923978503880856) (lf 1044943975603830854) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3162407) (lf 9002839867066505691184) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 8264825971336519286800) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744817) (lf 7822284277342989189172) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1099008060578234376) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020136461) (lf 819744752580083736) (lf 3020136461) (lf 3020136461)) (node (lf 130303739076749) (lf 711652306692849688) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 882790748511567884) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564565) (lf 1062946279149404182) (lf 7852564565) (lf 7852564565))) (node (node (lf 82814444134824463330082835) (lf 963857187447791646) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 6641602571436743295004) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 792723704772952100) (lf 64327135043605) (lf 64327135043605)) (node (lf 3162371) (lf 135253889826896) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 1144013272338382900) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 8265042151815214858270) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 1062927586511929352) (lf 1663131) (lf 1663131)) (node (lf 3408183) (lf 8560226100085774745656) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 7895918111459421437968) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 1062963870664622092) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961376916589078724614) (lf 1144021517937393688) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 1008889885857480728) (lf 16040386703) (lf 16040386703)) (node (lf 5436383245) (lf 9932333076) (lf 5436383245) (lf 5436383245)) (node (lf 17114783975) (lf 91270471270436) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321931657363) (lf 109962102112296) (lf 86321931657363) (lf 86321931657363)) (node (lf 93694038668630720082395158) (lf 8264961085922410414108) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 1044926383417786406) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 1144021519950659638) (lf 10268893321) (lf 10268893321)) (node (lf 1466523) (lf 900818886352863272) (lf 1466523) (lf 1466523)) (node (lf 17114587351) (lf 1153003977105915912) (lf 17114587351) (lf 17114587351)) (node (lf 3293509) (lf 1062963874556936262) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 990895282651873428) (lf 1008916280780783688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 1144037459110920232) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1153012773199069192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760605869320014209030) (lf 819734301515366416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 8264952072126085890064) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 698134917183275016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 9002749779680795328532) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460881) (lf 7379562404179991855128) (lf 12953460881) (lf 12953460881)) (node (lf 1071978771065159822) (lf 11141341222) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007225) (lf 114361021104176) (lf 2007225) (lf 2007225))) (node (node (lf 1237015) (lf 900814488306475052) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 963857187447570462) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255833) (lf 140754334187576) (lf 15101255833) (lf 15101255833)) (node (lf 3440925) (lf 1062950678269722662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 17114325175) (lf 9371810775139363586092) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1062957273326321672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 734172511369134104) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 9371900831738748370960) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 138004548091912) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047094321) (lf 1153055654958497812) (lf 7047094321) (lf 7047094321))) (node (node (lf 97316511015049) (lf 810734798842003486) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864357) (lf 7822131141761518780444) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206673) (lf 1933339) (lf 15101206673) (lf 15101206673)) (node (lf 1720444884026638398) (lf 15839297604) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 100615582834823) (lf 864790088998453300) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 9371756724247253647390) (lf 12416639157) (lf 12416639157)) (node (lf 1558297153620230170) (lf 1107994367903711259) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326247) (lf 1062963873080541232) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3277175) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 6346382602065745772560) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 8265042163909842763828) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 90169349013516) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321394720901) (lf 864774695835664408) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486540) (lf 7084261376612771282968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638077641) (lf 1071941932861472780) (lf 15638077641) (lf 15638077641)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 7822194192156302082076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308434414017740820) (lf 1130512369127571492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 135255500439656) (lf 3227907) (lf 3227907))) (node (node (lf 13745439023113) (lf 878307492667850806) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 8265105202209998159902) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (node (lf 3211577) (lf 140753327554616) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 819734300642836496) (lf 26940786663461) (lf 26940786663461)) (node (lf 5704818693) (lf 7822320312737077985344) (lf 5704818693) (lf 5704818693)) (node (lf 16577781927) (lf 17181032462) (lf 16577781927) (lf 16577781927))) (node (node (lf 1215988393071165446) (lf 89620666974236) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1071961176731369614) (lf 7084324427007554584600) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 182523896823820) (lf 792718756500865044) (lf 182523896823820) (lf 182523896823820)) (node (lf 16577650871) (lf 114360215797796) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 116561319460904) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 7896071240443822080028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104422856248672278) (lf 140754334040102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 8560081973902582349860) (lf 3244303) (lf 3244303))) (node (node (lf 12416393353) (lf 954870336271843392) (lf 12416393353) (lf 12416393353)) (node (lf 2056347) (lf 864791188308672552) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 101164197019656) (lf 17114587295) (lf 17114587295)) (node (lf 3260743) (lf 1153049061244076102) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 10551816850382935736334) (lf 963886874261880899) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 7896017206044386557996) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 9002803816279254106120) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 900827137522073616) (lf 84122371432581) (lf 84122371432581)) (node (lf 89462576903014139050622984) (lf 7822239221555506102288) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 40136939708425) (lf 747682759421771784) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906668716) (lf 7674674278363839266836) (lf 15906668716) (lf 15906668716))) (node (node (lf 44533509398543) (lf 1008895937198424092) (lf 44533509398543) (lf 44533509398543)) (node (lf 3691421747) (lf 9371810764144247308312) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 12349300792) (lf 6510223433) (lf 6510223433)) (node (lf 1908921) (lf 17181311024) (lf 1908921) (lf 1908921))) (node (node (lf 47832447000599) (lf 963864889196724268) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 6715389548831227346974) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843413) (lf 1044942876092203076) (lf 1843413) (lf 1843413)) (node (lf 3359007) (lf 7674737338654227218470) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 5829855753602429288464) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9371900847131911159852) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1062958372837965832) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 89620398538776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11068316686594672459788) (lf 6346382606463792283672) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399367) (lf 698136016963354636) (lf 14027399367) (lf 14027399367)) (node (lf 202317119488048) (lf 107762206408726) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 114910844559501) (lf 878301993499017246) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 774704900767809564) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 16846274670) (lf 14430150867) (lf 14430150867)) (node (lf 9445881521099733975230) (lf 114362497499206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782145171) (lf 900827139937992756) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 7896026205547059920926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810587) (lf 140751448268880) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 1099008063262588976) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682161262724) (lf 7895909104260166680592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231119024) (lf 9371954894725486215220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274535) (lf 107761535320076) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 900827138058944536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879669903) (lf 8264852997332330070040) (lf 11879669903) (lf 11879669903)) (node (lf 8560226109437932765320) (lf 16845488142) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826975260759) (lf 8560172038198548529174) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004465171) (lf 107213926793256) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416773) (lf 1130537657895387172) (lf 16443416773) (lf 16443416773)) (node (lf 3416479) (lf 16510713974) (lf 3416479) (lf 3416479))) (node (node (lf 10330428896601853558792) (lf 954863182198366262) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 864785690750451752) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1062930885046861832) (lf 6510338079) (lf 6510338079)) (node (lf 3375425) (lf 1153030369411907652) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 684626312694005776) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061863) (lf 963849490866176016) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026930679425286276) (lf 7896161332227578953792) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047028777) (lf 1153003977911222292) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365063) (lf 774704902311346204) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 8264916047727113371672) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966988999) (lf 1044920335634071572) (lf 14966988999) (lf 14966988999)) (node (lf 16577896681) (lf 135250937036836) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516071190661) (lf 123151745089571) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 7896107269240841109532) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134423) (lf 891809493645049904) (lf 14430134423) (lf 14430134423)) (node (lf 3522833) (lf 1062950678135504932) (lf 3522833) (lf 3522833))) (node (node (lf 221203) (lf 1008911880586788928) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 900825483422728232) (lf 4362575917) (lf 4362575917)) (node (lf 23623114846) (lf 127552476479496) (lf 23623114846) (lf 23623114846)) (node (lf 3408201) (lf 1153049061915164752) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1144030864524427348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341879) (lf 7379517379178834346028) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547))) (node (node (lf 684626317392527492) (lf 963849490866397200) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736873683535806474) (lf 7379562399781945344016) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 57729796874309) (lf 1130504670667014152) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718443) (lf 7674728321559367811092) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398537) (lf 1144000075715338268) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308936883) (lf 9371909843336049639448) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 16845930564) (lf 6510223377) (lf 6510223377)) (node (lf 2056427) (lf 127555697705016) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 1008913530458210348) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 7895981169550786134046) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843401) (lf 1107993268392067099) (lf 1843401) (lf 1843401)) (node (lf 3522847) (lf 9076734924254977064998) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 6715299469142098378768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702576) (lf 7084369478396991160372) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443580645) (lf 1153035862943596552) (lf 16443580645) (lf 16443580645))) (node (node (lf 1946296333) (lf 878296495538143256) (lf 1946296333) (lf 1946296333)) (node (lf 130304007577765) (lf 7379400274593406222360) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 16845471756) (lf 13490512009) (lf 13490512009)) (node (lf 16577880243) (lf 134150485868566) (lf 16577880243) (lf 16577880243))) (node (node (lf 936845489248256140) (lf 900806791725080606) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973740181) (lf 900805692213231644) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 16846340214) (lf 16309182611) (lf 16309182611)) (node (lf 17249067201) (lf 135253218738246) (lf 17249067201) (lf 17249067201))) (node (node (lf 118209782145159) (lf 963869282075697204) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 7822284265248361283614) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 138005085782132) (lf 1826971) (lf 1826971)) (node (lf 3424565) (lf 1062957276547547192) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912192706764834) (lf 6641539514444890226704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 614467) (lf 8265006136212335362102) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 15838838796) (lf 7986798631) (lf 7986798631))) (node (node (lf 774704907278172292) (lf 1008889885857701912) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468623) (lf 819738698689347608) (lf 16040468623) (lf 16040468623)) (node (lf 1925323) (lf 936833944174329870) (lf 1925323) (lf 1925323)) (node (lf 13798732086115580952630) (lf 1153035863883120662) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 46732801155093) (lf 100059182333987) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424767508519) (lf 9371756723147742019612) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 828753601303609382) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 17181868148) (lf 3547567) (lf 3547567))) (node (node (lf 1261038683667202056) (lf 1008906378532118582) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564843) (lf 1008900880973791272) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 7231799291609604079624) (lf 1843423) (lf 1843423)) (node (lf 3506497) (lf 1062977068562448452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 734173610343907344) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 6715389541134645952528) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504451858498) (lf 9371909865326282195008) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108541542600) (lf 107762072190996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187983) (lf 819744752848519196) (lf 1187983) (lf 1187983)) (node (lf 4362477613) (lf 7896017195049270280216) (lf 4362477613) (lf 4362477613)) (node (lf 16040730767) (lf 16845553686) (lf 16040730767) (lf 16040730767)) (node (lf 17249001657) (lf 107763280150566) (lf 17249001657) (lf 17249001657))) (node (node (lf 117108525670533) (lf 139648916504616) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 8265105201110486532124) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 1071953478740197424) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162391) (lf 1153052357497307172) (lf 3162391) (lf 3162391))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 1144019866924613672) (lf 4094074909) (lf 4094074909)) (node (lf 17248821471) (lf 17180983304) (lf 17248821471) (lf 17248821471)) (node (lf 3391821) (lf 1071986469256413288) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p31121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x103c1ab514d845e09e4130514b8c7a41728a4c1eb007e02828a3c23720cd4516377838aa287102c1645141807e029223cc46308f144fe240913d81d21dbc3f6513b8b9e083289cc3d705d11dfe429877e868b118c0248476867f0d1419f83f0811f08bc0475137828a068284bc66508ca12f484b51358cb21202878c05909011b86370862e90ab182486d4833896619fa3f3c8551066183a2bfc23704d902462bf87e6811f197c8784001811e0004048437986f209b2264c463099144ce33090daa26303fc0a046df8f1a1e6236ec2a907e1182e36f860b0db9132602684c908f144be0f780a6a25b10d42f78224a23320fc33c47cd86ba0cc43e69118a25715640c251298586036a869c679219620ea868c465096a43423c1c45b00c612542b4865d0f060682816c64b0aae434a3f7c46320591e0e3c187ee8cbb19742b48482a24f442402c883f011a1d9e4118766a24b079c891c06901490e36336806d091d0e2e1c583dd071942fe11690bea23308bc88c5121838e071400680fd01411eae3d5876f909a1dba88fc6290c3a425a88ec00d0012070288dc0090385446632b806104c51e0e4218782a22f135405343598dd21bac0e2435586b20f541aa506780f2419a88ac5df0c0d41ae219906aa2270fec2028c108393004c06d41c5839200540e2455d8dd61572888d11122263bc41448f1ea2270a3414a8eeaa22337dc6f7828b1bd13d7e7af8ef906663a32887cdc91bf60ccc6f44697846a011c128469387460e541cf8b048c271a5c3098692a21b030485b82b52217217c3ddc8490f75442632a86788aab15542e4410182020092883c42b070944160a481c2a20716f428551018c8e41723a4c65700ca19e43a4883aa1ff195432b8f96a1fb05240c450fb8bca172287cc0af01b542b621290aca1ef0da443587c990a21f2223dc4630c9611ec2e78561088541b6218906c842307e410850f583fe07e406c50f384720a8c01250db80b2436a878c35f04c543be212844e8fd31d843a4c7490fd21202876c0170c5d43ae330848188ba1202874c31b07e142ae0f390aaa1cf0f641f582c8a1cb01340c250e3846e19ac31750e1a0521d822bbc1510aee150286fc08b0f471e8c42a8762a1bb40a441d50db88ba120404590d98fd2214c3b04ca5894a126465250d78a92435642e880b90a2202a869c46309964346021847890b3001c3d088530e8d1d5e42c8757104e17da867c3fb0e4543363d090cb90a61fa2864d0c921963c041378ef0a1970a1c13d8ee6a1933ba478882751df5431e1af8bf0848f08b412350c580d20282861c06700da142a860c4010e451aee38e86bb0b9142fe1968635006e09223e6c3a90f4f1e9c42987cca17b05240c240e18bde10d439c40dd81ba002c070502f885a40ba858d0b10bed42ee38d85e70de21cda85cc1f5083a064c10d50b7880a1c9a85ac3fb0ba642ce2fc90b1887e42be416882f0fbd08960fd822488b3178422c50ad85420c2c17744598e361d0422bc4290e71089e2b787590f3506362db85b1044d061e0c3800d031902a622c83d308ad029e0548009014d42ae03480a68e9b013423a474b800e1d343a550a98166036a853c5f9214b1cbc851c8651049414e1859052a14320a43c4c8510f11427e219873aa13b1904239509b8c8619fa84cc635048d425611b9094a103119484050978afa123a84ac37704d9157621787348aa7154c2ae85c8a1270c8c1f8509186360e1a847c04d031142361fd843ea11742143e7473b8e361cea3e8c8430fa14226231847a99cb118c11a804f0049212e32384728eab422433c457f8eaa212a27bc4f309ee15fc2e44ce399ca338c2e45089a10a20f2843c64f009e11da842c8550f45420e1c98adca10315f425b848e816f07fc05b481385b20b541f8479790261e5a83fc4fb09f20bba3afc79f0bf21d7c4185077a0ee1e5a83ec69905dd41ee337826c8f2717343c950798826083a83bc867104941d60bf816f004905e60b58179004941ce6bc84fb1aed41c608482a105dd083e2e7820ea0df41842fc506d8bda07ec0848226a0d71c6c2f586a70e7141a62068454a0bf07e482f477d90861df23e1c75f0f851f9642a87e4a0cf19c41365065904a203e433880ea0c71e3441347b790b61eda830d01f104d2056407881390ce215a3acc75910251f2e40a882f0f95417e20682108e6b1c6c39a505d8d061a3a82dc7bf10a2217282cc2a105d5211e3ae88608eb71d6c423505788061c9a82ac86510ad414e205844ea0a30edc809504f871e41361f282f2a09708e411d83f0a0930a84167504784ea3bda822d0350879410e3ec878d90b61e32820c105044d40fe23384690b9140f629a856e908b211435b503b861210fa81cc31b206f0a8420783f0840b07cc1025035a03e1f62819c41102e6110a818c211041a10440c4502f83f606ac112502d8c9611e2815c7a12053214c3d3502790e210ec3f0c75f0fc140960a48024a04707ec11350218d6a1c9c422c845203f216c42c501d83ea0c2420c843f043a406e3eb901990ce1e5a80bc86f0f3b20bc3ce486590ce219280ac3d5070d404e204844ea023103c165500f90ca219c3eb4793882608423aec75d0f25083e0fc8175041d110e0fc820e8883110c1e08440a01b07cc1fc8204a01707d42eb8419043540261cd84170881) (ReplayFast.packedGroup 6 0x19e2908c04704a9483e32682529067190441945798c9e15e2906c2850c720ccc04387a30491482e2f49022a413050406e52078c9e013c8e7520585ca15fa901c04b0c9a0d3412b5201902215aa8ffc04908e921062588840a3fb044c86d48498056075442451fb8c6a47828fcc64f009e42228fbc02921b547d62e4814d0a81457e014805322bd47ce2be84b110a115e602784788aeb15e42ba85c8a2331d9c88c4345895e0d128f8c5590e99131632084c50689461e0269186a3df00bc86d48179006205a282c5030a0947b632d8260a3d70d1c12b51e7865e479a8f4c8630e51479e31c8248a3cb0cb45f351d186360e22845d08b0751458e03a91d085770aec8b1861104ae478e19e881285770aec1a18250a26b014c89a90d9a1b20222862c1e72189478601982af048d477e01c832d04914776030835d04c5476e4058818a1f700ec24a90fb049147068e0883ca35746ac05151d9863610ac1c451d78c2209520d3c1a702a547563218254a1f7421441e91088a6f14dc87d51d380d2027a8e8c6670c86473e2bf825705ca09528e6c40b089e0f7c16751cb857a09528e4c06903ca027a8e3c04104a1471602180a2a38701ac04f51c1a10a09228dfc5ed044946f602184cd014546ee25d80a2a37318d433c51b78fe220fc8ccc657233146d632b828104c13d9e33080651ecd46ce1d8844ea36317dc3bc8826a27b017c89e9134a11f052484740ed855218ba075c5b90b82143a002c0ed000a03aa8d7c5bf0b8e142a8d6c63d22ad46ae2d2809e8ac3158484451a98c361a328d3c42f07e146963c6900ca3470f5c10851a18586184a8cfc5f10e89467686590eaa1a71954240863321a5466e2f79022a33318cc33c46378c6219e2238c63708e121062ac84788ee71dcc42051978fa2001a3a7c74f01d146560218f74a32716ec3035191881a110a8c7c427044146362168220a31701ac05151898642054a7bac64108ed3d8e7b18f751eca09ec7b6474f8ede1d3a8c3c5610fdd4616036884ea30717bc1144d4f9a9a353c2e4504f8856413a8c0c5ed044545fe31e867ea2fb017432b8260a2f719a42475015a02a1142886c05f22193d9e7b390eaa2eb191c23b51698292216a8a6c5b90b82142a893c42b070d44860648024a21b43ac3308f66a133407c82b50418bc6408a818c5cd082208427b7c5cd04191eae07487ab04c13d9e3f987af04c13d8e7b18f6f04ee3d9a7b1c27f05223d8a433c5ed086a408a3bec77d000d216e0e181c7085a214e2f6902290a319c4247484f8cca123a426c06f2241212624e9126908707e481848378cae45a241ac405221920be20282b4905b019c8ba482380a64532410c6630cfd197622e865c903f08b484c421783ea085a10ec1f5043909161168244849308b4124420783e6081a101c1f30405087e0fa821e843707d410d421983ea0862132c22f04c90976117825c89071174241425f845e097a3f1c43120811e7e3f1879e8f2b1f8c3ca47778fc61dda3bdc82f0ef52016417882c8fab20bc40247738faa1dca3b4c7d50ed11d4e41187528fe3208c3f848039092200a3fdc8490ff51ec642487b08eeb21243ba47f990a21fe23dfc8510f7d1de642d87788ea3216c3a847ff90b61ffa3d9c8670f65051e43381468f8b219c3e2481d9086213a14fc84d053d1d1e42987468c1f20dc307481b906a183a2d7c8210b5d206640d85ae902f20742d747b3902e16ba3bdc81f0b5d1de640c85ae853f1ecc14f41478ef2051a3a8c77b028d001e3a880068e9f1d3c00347478e8e001a3a9c753000d45e6311868ea27707e489d513580be44d288fc077223d445e0f791168aef11a42bb50eb80ca43aa85fc28b217d1d36231874c831b109c0c65053884a414a22bc71b08ad212e231884aa13b118c84e509580ea4252840c0772101426e333909a8f2707e43c9415383fa054a360c71d0d811cde38d87368e731c6c39c420b83f2082a106c1f90419084e0fc821284b308d412c4257846a095a129c23504a5095611a825488eb118c23a468b8e3e1a2a247c465091d0c9e11d83268a8311a42a04251846a0942111c1fb044508a60fd8228844307ec1105155880e1c9223bc46308ed11ce2318472a0f701d483d466d8bd645522c0c66d0b0142ee21790ba81c31c6c070508788c6421a8bbc3e507be0e1a23fc65508ba434c23f42d383460092166c2cd07ae0b4a8bac12f013d45ce097912e871b12fc232857b071940e6323834485cb10ac81c426d80d608dc33582e105ca09b23d7c7d50f5d45c60f5803f22d509b6136837107e145be02184cb224945b62f3909e8f9b09fc3e6516b80d602928b4c27f011e459e86e8678a0f708dc1c1907aa2cb1bf4054478386c21e0a8b1c23704da0dc44094379846e0de2404c85b1011157e82184388aab157c2aa447188b611c2131c22f04c5458632a87e8a2bf0434045515d8caa1202833c23720cd456e081802484c308bc130506786ee419a8a6c6572299456608c808a86f319bc1bc51578d061a328aac6a7213d454e870808690731ebc30787d51071425e03b90968a0b14142e4458188ca01dc2c0848ea14f1754853451186b6451a286c50d0b761442365c6370a8e1b2a3b5c8530ed545060f591408993190426451518bc2181a3e9c0ff014d13262ac84c887a3219c3e983d0a29f)) (q (ReplayFast.packedGroup 6 0xf640ff907f197233e46518ce505924402651c4f91946128c24e932c9947328c24a8ca099f334c465c868320fe0fac0fe83d903fe32ec3238ce519a30b2434a4cbb9976128c2528d949977329c24f8ca0997332e483f8d132626129499e4cb9a0fe12446898d3107d60f6498782c9266a128c24e8cf91982331c664802d0c8e48cc23984fb1972155c9988cb719a2014c90681cd039e32ea67cc29307b20f9c3558d551b360abc323923308e633e42ab8dc306ae0ccc5ea5335a626344a987d07f1a264c3c989c6ab19614c3e0ff81fd19ca344c25190818d56366a83fcd1319220a4c99f9313261e00a408c933520fe4bec6d5507fa67e0fac1f0907e99a7014c02a908119a536ae3558daaa66b3244689933f26264c3c08c8293266a13fc27c8cdd015a014c9a2d15f0ec21dac07453359922344c99f9313261e046499a530f83fe07f46728d13198e4cec9878ccea6771aac689530f805e4c3a989d33f1a263244355933b1982333c016930f89f233249879312a6874404663530fa61e4cc299dcd130d564cfc64882930052046499d84f91a694d06261855708e54cfe68986af1a4d4cf63558db4a6774bec14985c70b7e16dc2e18d4f242e1aac02b80531b564ce66b182e719b932ee9928cbaa66f047c08c8ccaa66b00a498953338116016469153318226046465b532f8b8e16fc284513d815a043c89e413d8a0e04f289fc05f227d47ee14391faa65b13e46c9532b83fa07e40258184a6531a0c871532784ea351a86cd0d90cb94c960fe81fb0afa070a991c6330c6a35d40278d46a643016402b80551aee35748338d02a63f0a541468d7123d6351a98ec647098611da98dc63d099e19fa98cc61b0d294c5e333867ea62b0cb41af8be2a6270a4c97d408780aa073c04353119a461254695530f823e13fc665530d894a141c6d3530b8082342a984c37722394c1e27d8db4878b175c1e251378aca0d6c02a81cf226d15ee2bd8388a60707f40ff9302a60b4384045530384aa08d430b8024a603106421e52ffa5fe09bc1428c96a5ff351413c8c94a5fb4bf4143827b1a894bf66a8826f1acd4bee32a90daa5f3065410c52078ce201e490343498692094a97bc0c7040d4b6e8228726837708e411b82e8836b06d40dd8024869b0d3496d52f585f201fc09352f3885a17a40de8224a5e3174c2ea8c7ea5df10b40d58220a5db17a40d68224a5d710b40dc82208eef1ddc41843c5843a0ade83b85f685670adc1e282b2a5d3219480c84212582087434c80e30a254b9e20180bd040d3f662ea85d7178938ee7ec8e3b092e3f92972c6c925c71ca486a854d8a6a1532970c5eb0e6d4b7e0b98354a0b738047bd82811ed10cee82d833aa5bb191434786230da54b6e3268258a5b310cc178c6e90bce1cda176c2f107be0bb296bc17522754ae620892b8a5ab1ba433652d3a0de42da3bdc77b0e4d4b460c780e3043d4b3e3f085ae9f4f1734819486b90d61cb27b6cfa7241e3db2966c4290e824b12965c0b904154b1e1de92c6a5930ef495352c78e86114a962c409076e114a961d1470a194a6694c885ca58310842ee872ea57f1a6481052bd89c202da95dc425061e113a95cc173041549c63248254a48b05549385051884a41428f4c403248a1b243ca91e88d7b1af42a052b78812114a8a8c74122a141f6071907ca55302e495447b587a21ed4158526d8b9a49b295ac3b908a51ee61fe8317072a08fc19a87b9056d3dce7b98fb92567192412952b18dd61cda957c40924494ab606084eca5571cfc83552a982aa082a953c40d08a5414618790508f731efc3dc52a5862e4a8e3648336a54310ec94fc7d9253b407c85b529b8d321cba94cc80b0a9903d627080f4a52f099c883529588361cb28d9c42323654a4e15080ff05d14a3620086c90e4943ce20980d30416059c0b892350b66024c01290f324f204bc05b40d181a24a32948c2a1061a03fc353843305dd4a3e1cf830508754a36065802481eb03d405b528b86360d4a3bdc77b10c14a2636a818f07154a1e21d9285a06a1c9a941c7d509d14a0618b833788020cdc392527f8f921e6a93ec5cd08852036209927c8a7314e40a947c3901a1f0c19d527d8b9a48d293dc3bd089d49e6069820b059e0b240b892778c92095a93ac4070e4d49ce0b98352a4a3102c1859250a4e31b0c1a9526f877a02a2936c52f222949ae0aa8354a463185491852698a424082933c743077202a2932c0ff2159498e214873f08a949862f1902ea4bf108c1d98452a48310c4920525d88421cb480b821ca4b7056c1024337a0b60cda92cc3e50595495e0c08442a4ab202c2a45253861e49462128454a49f1094177524d8b9a4642925c6d90e59492640b84e8a48f48e4275524587fa031c921c1630405490607d9040a47f48e4101523d81f60bba91dc4ed2473200c3c847d58faa218291bc85f100613b291ac0d3042148ce0269174a463188c346501388460eac809522f80960942916c18f0daa0e22915c64304a548a62e6905ea44f1734108522588460ec422951e18c764782911c1e122094886321921f808209528c2c4c12309422e8f3832f211548760298113010d477e0ea91df0f460002812c06f2049486e8f0811921bd052e0a58326a4331d8481491b4a42f00b408c90df23f548562f0873688e3151c23852138cae) (ReplayFast.packedGroup 6 0x11c4048c0910d9535266a492329abf48cc004835d1abd35268d787171a9148ce04c8c90a25702646488d5f0c920d7415f804b04a60c4c1dc83d907ce0d4c3858d17052a34aa861d0c32255357e8d78717099e35266cd8d459a920a2413e8d449a93357c1398d48a35f342c1468d2a9b1336241468d489b6b0a546da5133a266359c1398d50a2670a041468d44a25736241408d5ea1bf325c13a8c94a1870a5413e8d669b6f0a2c14a8c949b6b32ac1448d509b37199c8bf4d9585b6144a536c649058e095204ccd950132199c26a917e8133343c04c8d1704ee09c45364d958132345c695828b052229b6685896b1a2502660f7809892d701041ae409981320024021803d027a32f468e896b09ce349a4b5c1391b29026604c882d905a25ac3464a4d830a0d5a4b5c1fd03fe25aa416c1fd03fe18943138024813301b404c882d14da46ba04cca6d1b6e366c53680a5013e02640948a4d09aa36d2526c5c703fa16fc0ff8237149936de2e385bf218536d697e8d7b264e35726cdca6d0b8e16fc324835d04aa0b1c6cd4da18b8e16fc6cdd0c3027929b66ca8135027204f4035871714d9365626880a686bb0afc93841e583ca4c248e4425d84f2074c1ae921d21c209726c3c7a3217d35b624b84809a6b07f40ff823700f20092683c2dd0a1d33d631d803b21be091a66ac273011533462ee821c9997126c9864ca19b0209e46b64bdba03610f25eccd7b093a35da536cd131a5609ec687497583fa07e4895477d8efa35741498d668efb09e41408d7a8e1b0a3c6af4663802e0064331870c82cb1df40b2485589ca1eca3e9c13d1a2632f4087811919aa019c648413d9a6204f404c88550fa525ae30b861900491eae02e87aa90ab191c02184c708ed1f4e04c83eb07c21f4c11b885509fe0baa42ac3e103751f4e4ba83d907d604f44b58041059221543e980991a264c2c65e8d1d055e13445ec931109f21aac69a4975827a25ac02088551a260a1c685496b83fe07f40128885910a34c245dd3111a39221631286170d19215669587d3813204f469883eb07c218f4269867f0cc6199c17540999a621f4c6cd8099235a36ca04cc13d10aa08dc5368d9b1b2a332c3e9866b1a2634c40fe81ff05ce15fc66f810f013219240208257004a11946d18495110a0a441d78d86910b07f40fc81fb11e6249c442896b013a22ec5ed896f0b0e070c4ba81951a0d2f6e2a1815d265633d204ccd9b1996344c42a87d305ce337c087813d046e29b46ca8d310d0616dc1f583d903f2170c1648cd11dde0a1c650803f01322f64235869117b619142b14d9b9a261abc6988855027a08dc53687d3235a366c2738d969b371f4c6988d6b235a33326b5c6af1a25293601284650a151f4e3e98d13149a36d43558db2949b344c09e88550fa608dc5368a4d09ce4cfc6cd4d6188ca14223e9c5c7027a21541f585bf07c2199c2bf82ef0fa61422668cccb055e3bba3e9c3e107ce461426087d319630ed40d88a72994f057c972485587d60f841758ca710aa32c2661c5c70b7e16dc2e18cc9055e353a65ccd670d5635aa658c5071a45329e1f083eb05d129b60fe81ff08c6010c0124a4d8d5e333242ac47d07b20fac65882c91a4e04f46898d3110aa4cbc65c8cc3194d026604c8a4d018e29b2661d2fd0086342c1578ca0997334c434183d907d632c4164923290ab11f42e385bf0d5e21546664cb19a4e32f40ff81fd19ca329e2738d1c994307f40ff895512ae0092419c279226519660fe81ff241a3394878413d9a62344c65c8659027a20cc31e9157265d21568a58508906733346558db31b4e4cdc02c849b005207f40ff84e71b2e33946a8828510aa486a09eccb91a5634c48d687170e2204f44198659196636842508db6906712f44194c8f8592184a419c6591a2620cc6478ca6906719642df85c70a1e344c99b8833051e345a539c6ef071120ce07f8a72827b04f43388832991f1ab4658413d8cb2330c6538c8f03fa07fc6508d31027a331c341863d07d60f646684cc787d60f841754ca199ca139c650470d8c7a0f9c2e186830c5e1c3438186c09987196468981fd03fe331c13c92ff198635946728d60998f344c32c9337027a34c431e93351986015c663933121e2022c3b0902923da455c667533d811643848f64cc7a66a196466584a12662331a99ad335027a1994248933ca67f1ab46ca515380ae454c8f6533da2fe34c299acd130cb24cdc09e8d310c7a4cc48ab8029266a015c0458761205247b46da84e71b3535862738d60a6634cc409e53359aca1ab46b553318cca20ca09ec6591972344c1f581fd07b207fc6668cab1b66359c08c82790d5a36ec2738d9719ca0b246a882af027a29b26e1c28f1b11196665c8d2b0cb21c4465946598cb2370c2e385bf2662199428953318cb2370c698863d265a12e433f46599a621964248930f8c7a46a433f50f1805200bc663465989f607fc0fe83d907d64c3c1648ce51b86344c68e8d23197a00bc02c81190cb21fcc3b4808b051e1c5c68b46599a6a13ec691865921e14cb62e385bf0a254c4e142828f1a914c3e3098d30a6070f641f3922b2606012c1a9507f875e0d4a6e1cd310d06370c83f92338c7a1a3a906c02d0052330283fccb91a550d36025834c9b8734c434183d907d60b2467cc6490d1932e669883eb03fa))) (q (q (ReplayFast.packedGroup 6 0x199c98d43799a6246b400043499a6200048d68cc6858f00041638d30868b0d1451e815d14a10d160b1815f14690b1e33284bd22fd039e33284b922fd000603d8d3101ce0004248903906f234ac2518cbb19464202000cd2b01ce34c40fc81ff000235ac1a48027005e00b416380df0cc6191c1a24349869235ac00085c309f2359402b8609011213e42838cdf02264c1441145c38692331a240c11301150d266b580010692344c24081130b85120628384f91af2044c66f4349811200042328d3501ce011c6b5807b03f212043b190850692141c27c8eef103e0aac904460989f235e21a4c3eb07c20bbc23e80e306921aac83944818ce2022c02984810a0e170e99d83488903014c6698cde8693171c2df85b70b864c1c67142c78d96352a000c0e71a620d242408001004e00bc016802b03f207fc06f82c71a9633b43238559211100060fc81ff0002182408580d88c131824000870d011234c40fc81ff1b4643d409680df19ba0aac16380531a9a022c3d1881e8c130004044811f0c121d8c9994609823e022469885c703f216fc2db85c303fe421406f82ab058e207c3868d4e800334c43418001008e02241558609210a207c68546098c121fac8ae8d228c13016402b8053267100060238045009202240fc81fb01ba042c30487630116000402c805700aa07346c98cf31a9a358c682863323be4c246c24609811234c4842860919e2352c31a82490d220ccc3228d9c8c131f9404486330e1a33cc6a691df08e236143878dac8903022469881f903fe35dc02c84810c12022c3b18767210a20fc30680df26464422306c0891a620aac163881f1a8d18260fc81ff0c11120602c81f903fe042c240802701b1120608581f903fe036408584808693039c1a4810b0c1a35dc02c90f5004e120632a808903f2011c6a380dd05561202306c10b011207e46d580590caa1aac87a80dd004e011c1558d550903207c86684808693039c30683491b561c3604492fa8cc70b1c77743499a62009c01686ab03f207fc1a48d548c1b039c0448d3103f207fc3318609804e00b46a38349858e037a073c13d01ce01c41a4860919723572304c089027a039c03883491a621834304870d0e8e00a466286ab199d1d1e09e80510fa6022490c808a8e1b04f402887d3199a359c6dd80292679182609e80090eca18243868da68c131274304434981ce13fc09e80e700e218343e983490e8e35ec6d38ccd1ace00a441947478112183407383491a621a0c3e987470caa436c87886470d191d1e3068d770d5e368a1a4cccb1b6612746d140e78c1a04f402887d30112039c1a48da719ba332405693450c13124425190871b250d2609e80510fa60224304849d0caa47dc32a849d011232dc3f483488c1334c46bd8ce1199a04f4004870d227a36ec07384838c92455a073c60d027a01443e980891a620fac1f081fb21ce48343b2808b0ec61d8484290cb0ed21174174826705de01d40738d7b1aa233346708d09045a486c15780ad0e9618245c2819b0905039e22e87d3027a0144044920d01161d843b590cb21ce1954241876d19b2330468080ad01ce066c0cf895f0e8d1db63e9813d00a20224045876121961954241845d0ed61d8c116876d19b6331468180ad0e96066c073476d81121954698921723de4d0a3b4cda71aee330c40f8d4c8ecb439c09e800917b21d9424e870d8e1a126c6d947659b4e128c6c991011b551c3624e8497263a365a331cbd91aee35ec6bf865321b5183609e83eb07c201e403982e886f335ec2518d748693457c65e4285a0de1c9a04cd0610e4d02266988349013248cc3be82850d9604f403c809924660a14365813d0efa01c40444285850a35ec1468d46850b0a4c1428d50811348cc2e385bf0a2602643be866b06f242543318293050a369c6708d091aa2117402c81130c921b2c09e8ccd001200a40568257068e33dc0e7814501d21db43b7874b0fda1d943068d6d0112365c24890868cc702641bc8bd91a0635dc6bd9321051a19546a384810c921b2c3f9813d0fa633143b480090052022498f81cf19dd0de61bc8295052635c21bccdc31af5026631e915706f21b2c09e80991922198c386807100f24cb2331c7030cc525d61d783bb0389198e33180991922199c38687131941198e1bc86cb027a026464889750e26198c65083eb07c201c417749758c7a0de4365813d0012095c00c8099192208d41f583e107ce170c386807105de1a0c31786cd0d811c364ba870d1ab925d613c827d1ae11b2e0238a6c86f302643658c99192a0264141837919391b2e3658d4726261c4c6ac46cb85120a146b887131b010de63898cb2869334c404c83d907ce0de4365864906ba0afc025825306a61c2c4ba82db069125d68618cab192e09fc64e43498b8e0d242df8d068d970de41a480990b8e16fc36582db19ca32746db8975195533961a4809906f21b2c16d85c70b7e33944ba8d8899cb0d2404c83790d960b6c2e385bf1b6a25d66cd84bd0a151b2e6a28c95192e09c464e437986920264365871706f11b2e15f861286f3171c2df837905b6341a32cc04d12e90de689990df19550d26895852d1abe48cc89581371a9219241ae82bf00960d2438b870b26050d26129832903fe07f467286591a3a34ac6748281052a128c6878d1706f20d2469e8d390d72) (ReplayFast.packedGroup 6 0x4c8e00681c6a6430bbc174866b263f01ac2bf50cd8e3a433280bd01725814c7621b92228d1710cc345531b8dd61df28e4d11d239140de2189036a62723841d2897ca6231bbc0de8388a61b064c1b4530b831e08926cbc5cf1b2d4c262ee90b882f70c6c90b82e50e3a05ea983c417073610f2861c15521854c1601f834ea6074c0c1d2839b17e54c0e585839915cd1f8e21985ef0fc6089481181c705be1ba297fc31d02920d3a8cdc31d06a11a8e0538dfe82f70c6c172842b0e3e357a0bbc6d102f60d52082c433235e0eec08286cf02ee466a082c43303f60414345c6a30d3e4332154c2a90d1545fe8bf86e6a5fb055410252fb8daa19b297cc3f90dcd4bd65d08d671665466e080919aa5cb359c5b35273887e1f6480f8724a4e31214286525d847a1b0c96f525b9986496680b821aa45b330c916821aa4af1e3417e924aa397472c5bf524b8fb210fa922c23b21a5488e184921b2445483620d920ca0fb4b0483e8cd0a46b06b46505233908e1c32911c32912bd439e35390e6a4370fec20d8d70854b1c7c15283f0a42f103c12686cf06a1483642b88632413328c6bd42d383520b4a8fbc79923e71e3410251ef87f635c28efc24d0d9e0d528e5d2e7187146d60d18538a2b7041c8ad51af83fa0c7481b50df880e4654102410583f610d438d9037063a0a842f780e10e761bd40bb810121be08a2080c105020105de125817706a9465642391548f231eec3c8518d8bde40ba8c1c16d02fa00928bfd043087d45f60d58ca0a2db1f642205153a0360872899c3e507aa08446e18013015e15fc17941b5836a08924afc95f225741ac37e866c87d70f941eb83eb01d9440658e819f15ad43ee0b48024a1eb2c2c6348195177143ce18f86c08123024401c50f186a20d4c02582549337266c4cf862ea1db41cc81dc3fb0e4e218c3f0903aa1cf10cc39d82a10212328486fd07b05e51ba6374916c8d17137c34550d3863a0092866c40f206e412c18f862ea1871b0c1ab508186060bf45ef507f85d63c3c1774dc38886370c10840eda09603b41f850738832105c5dc456f832e15ba787c0710afd370e02280da9b77410c2204d7785fa35da6dbd2b9162936d60cf82169abb35741ab4db387e2412c152862e9ac3119c6b04dad8dce2d0a6d5cbdb217110e680d84389b4f01248444da38036071a6d0c2c31e1d0cf619e83f09b3b4a14220473b8bde10d439d4d978302084a6c9c3470599362618484411b0b1f646c0d01f1aa933262e78cc89aff1bac3364d7b8fc210f26acc78d0dcd28be33686ff20d5257e62b8d5919020fec6ba872710c2218c3ae87e1145e257a6bccd67170535de1fd90b7106a218c1e587e1087d35d63a28f589ae34a1421f4d6d885a0fc26b5c047239533862088ce09a8b067c2ed821a908b1484422872692bf303c181844112be0e946368b21063633dc3738b82945f35145174d67a0ae211c9734d65874a11026b1d01f0e4d28be1fd8a33145e1b3c3668d5110c2218c3ae87e1087e105420c841717a631b40fd831b1abe1c7c34382e507e230f420892e71705357e3178d4f04d20e1a6aec3e505a135666408309072211043ec901f190235561fd87269aa31b0c3924d4f8dca1bb43174d4d81820ad26a5c411088535262f2850e9a8f030497a4d458606303a69ccc9921e534d613c915284bb015c12e4d2b87f64b6a689c287242d18ee31d90fa9a1312548694cc58da23312683c64b08e520b6213882c9a0b174c81e42498c720922653c401194d340e2ed92f8810f00ac0434d018bba497267bc41124e533ce1ff925a99e3012489441f780ba09820a3c1f7028d1d460fb8750853f08c414f47cd83a21f32677c40325ed330e2ee8cc2996f107c65b447180ee4c9201cc03908e133b6034922299cb10143944ce3882648d2670c5cf24ad2106026884099bf01dc8f94cdd84f645f232ec0630cb9336e21390408fc707ec3f14cd9881a083a650c5ed19411586325856090a3119469a44cd899a465203cc07910a1334e21392ec999f14742fc455f8abe4bda666c43d20864bda665d08720720b22664c443042202bc83a4cc782fe084a662c31b030241fa661c4210e593306203878d203e081492291549977057465cc407040932de2ec924a99671784217873699570fdc17e84389947177480c886504360d843964ca18862089264ec5d50bed326606992b8992f20942fb4c958326402a5ecc6eb071129b62e985f6946b06f48c64227844e086a4afc39908810596056803102c920ce2ed8195043520b618884549047175c2fc90a7104a1a6480c90ad0fdb038c10e47eb8bda1fa607e90228fa717dc3d1d0a30e591df62f784350e6d1dbe0d5842d07091db6207925906a11da63ca876590c61c9a3a5c5d70e8f1d7c10e470d880e081a373c0bf040d1b8637386e08cc710d48c1436d8c8a4ca21b5c36d07920daa306c0572369170e32482c504a915860268560898313048ca41e180d205240f081c684930ccc12444bd8c8e4d0225cc4910cfd04f687a813c800312e4000806d0c1220b469840018002324430485c30c120fac1f084bd027a01ac03382e88c13002401e813c8b87368487a85c70b7e04a6094850a897b04d487a44b9800232421bcc03b0c76091a1a4c63d0d190b1e00c90ec800334c400082c706920de42e385bf0a12)) (q (ReplayFast.packedGroup 6 0x93e0be824f06a91cce3999372a6f70a9c95e53798eb61aca93fd27f06cd4dde1a7864d04a94dd636c87308d9f0c6c36786cd1abd1b7638f86dca6e70b841c34d51880a0c6c3618d51232a215c9168b82a6e31a84352862ea6df21949b7869925814dbe20e81f520322194668836301c60f4414c82eea6db06e40d98024a6d71b8c03a82e886c7107c2ee8cc306c6086a9b4c045008e0d52371c6e305dd37a66fb8deb04ea37a29b3c0c1017e2d4a9b2cb1500fe2ff29b1caf700fe2f7a9b0c3f7087d4d7e3c481daa6bb1014393885f10061dd442b901906020304290883509da184c09383cb0b563c840e9821aa62310b498852118c9a48441a7535ba45a4d029accd630f3148b62ee84212459442e85b910b264d48b680c886524594ac621792b08c9b0d3c3268352a6af184c78953558daa160a9a9c42d070d4d46208817d06aa011c105533f873a2ff2394d10b0e5135b618d8d6ca66b0d441f8823d05320ac2878c3510c9243c2993c0c10565075e3cd878903ad4c7623585490b5a13a23c8c79105694c1620d843ea5cb1cfc98d525b8e8a3c5a92cd03522a947260c7825b269946568ca92e6a1e74b9461150cd85163e1283dc7bb056536de99a8def1dfa0a0478f4d8f83e2164c0e54d7d831e076a6b9d043087927de2998f48844f176c113495f86120c1c5fe47eda28e144a3f1c3f90def057410246e784ea3bf2371c6a50afe0ba2337c1af252d198e00880230309137e2138452820f1774210831b070e4d3436a818f24b504160838105084a4c742158c5f08622f0c219810b17fa137c58a807f03261d146ff91c91d85137e1dd8107820a109498e842b18be10c45e183dd02162ff40838b1500fe064c1ce8eb5260a37ba083d31d020a10942198bfd020e0b6426f45c78b76033405b4107a63a04142128bfd0856317c2188bc30866320420a83dd081e1d1478387e31e4e041c13f8f6116e23d4437b8cf68a77101c37344df8e8a0c1c78b436f851e0a4c13c8f8c86cb0ca4395895e849b04048c041e58a761b8c36690f2820f17749978cc106ca35ca082d31d269e0414083824d03ca1a9c1d78c5f0722096c15082ef0fda1ba45e18c7d083a038c2ed819f043a1e6c3e492fb06d507960f2824d820e093438d9325020e0a84082866f049b041c082931d269e27dc4fd836f063609a4992935117fa09346be87451b1d0dbe9a7931d18be4d3c98e8c8120da2f0c2ee8421020e04144fd82a1081e1d146a0836f05de1a6433586a124b24b04866819310d218541268b1526560b2c5b8836d25bd0dbe5e189f713f6038c0388103043a1e6480f932b16e21c84361933f02fa05b48ad4107820a4d3c98e840f05ba041c26f87ed0dd20ebc5e1836f18f9137e08381e5a63a4d3c5fe81050e8a41b41d78c5f07762f0c0858b1500fe064c6ff81e51d85041e98e934f020a0b7420781071786137c38d86e918fa0dbc17285bf09c31bac84f436f98be451c20e871b05b60b7412d85db033e086c3cd87c90cda17ac36a851306de171c18a881289bf4c749a789f713f61d146a0817b269e4c7462f874517fa137c7938f59073a0b0c6db44dfa69e4c740838bc3190210843a28b71080e3c9c651878b0dcd041e08282db05ba041c331907b0e75041e0fd931d269e04144fb89fb02f6451c3a28bfd05b60b744fb89fb194217b403a85130afe171427084df0c22199c8d7868d004a3f3c801824b05163df2082c105145e041a88ec6a705e5041e9a7931d20da2f0c08282a1075e317c08382f30d3249640c983bb1629041e3a2810717862ff40858c5f07762c5403f81931bfe3b0c88e809e8fdb038437f873a820b4c749a7810520b21fb45e186a7202e32023f6c10505424c9a082d34f263a41b45e187ed0d32041462f934d031e4cb492ccc811ab310842ee9259258104163f6906d020a41ac9a7931d1786107434c8c810bba4b04437879d2612086c58a819f1a03164c63e47eda69e4c748368bc3020a0a8417980e30fda317c18d83870daa41ac6808c808fdb0a84179934f263a41b4082906b1786038c6408d010fc73c1c1af8f26820b4c749a789f713f60a843a2871b265a46bc62f8105178610743f687990d4e0bcc6ac87e316e135669a4915a8fdb4b543538c7d05e6176c3f647e3880e3562082d34f263a1d14996871b235e27dc4fd871b020a1f8a9a8d3250e3a1c7c317466f8d4e19b4337907ea19b43348714e33892a38ca9a7c3b920a5405e2109016a69b0c6c1c2534b8a4213b2037c22500de408a9a4c40f02fa03541055347813e32b401f820aa68b215c9a1c865196d32b601e809e993f326c64f8291195936f62d885b30a2535f62078dbc9ae71e6410d4c9b993635cc14a8d7c8c770a2c31d52ffa5fe01a40e0534190ae1c9a99fc40f06aa0d4c12590d2a67b00f40504dbd849a18fc1a84d8f9b1e36f41458d5aa3a70e740c98eb51bde44748e9533b8e7e114a99cc5db084232dc0cf9258a66f4cdc144827d1dcd4cde6f582711bd14cd699a827f04fa37da99acf01052a37aa6d6c40704021da46d6533386820fc2982c40f00d24c1404f4f6b9f26383c1448f6aa6630a2c773530584964c12997c72d198221a2996c31b0dd60e1a995c4071ac54c9e08482e8a64b0004172501785420ba482c80e30d32405c668476d849a1db23c3c8090f0d) (ReplayFast.packedGroup 6 0x7cc0fa8b3292bf409c65b47c18bda4c2a32ed34520ad121e0cf90f6836b17a40da4373807a07c2030c06120da2f4c1b98c810832303c183810518ae0e7c1fa9286842f064c10b4373a4a204140308c57181e30f411f87c100c2030461e4061a39601848368105175a10845f5830724a247bc6254061a79a01844af837312be2ff420088450cee16946394061a79a472c082810b00c2104c32e8dff014e4d1c2488051090e01ac7a08f071ece198487593cf0fe63c9c3d783bf06b6099232ec95f26ca0dce20d837187ea35c2160c5cf082603546634061a79a35044af91cb020a36b46a18f1705424f3c79383bf20da10ac03083f105823d62030c105077e0d6c085837306e20dd47618f071ec2018432f82650f5a1fc480e8dff014e1244290865d1e9212ec7a0501da6ca44cc1fa901ca79f0e7c1d18b14a79b49448e553cb884e46fa9bac41f26e94eae0ad93aaa79310ac9c653c7847e3be29e2c42508a54f0e7e792b31ef14f068368ba08f83399434b8ef883af107c2ee819303ad11463e082990f760ac20ebc1d704350ad611f8ee88537108c22840bb853602ec15a4d4981c6352241cc22f1072097a9dfc5cf0a6d146e28d81268a9b057c2a6530d883a108463651c3862e0e5c9864d498bca470c6a4400b8016006c0c44dbb874236ec67953bd9dd64e1e9c382048907120c1644369872e0da29ddc40726c54ee699587d8a7170c2c212938a85af108416b53b78856405a9dac4bb01411b0629f86c0a76721c439753b1a032219483e43378d92057c19b53af831e32829d6c39706694dd62ec9374a2ff0fe48bf53ab82be2df29d4c15f1d1935ee2008726908f4e14423928c90e3101c4384d73874235cc679487190d221c49c48d7a88a30ecc228527b884e49ea6d6cdad16854e9e0cb90f6a74b0c841c446f18de219b29d1d01910ca28bc96080e3273d392e0b18e4aa743176c646501d8836177480e843f01c61f5c80c88650436330c960818f0daa1a64827539f8d320bca9cec7c507a20d9c14c825b05d14e6e332862ea7330f541c4473387ca1cca9cbc42f0dd64e5639f8736a02b108c39f86eb2029085e20e87c520320d9c10b939384b6038c17452e1885e1bac39f92e0a6bf4d7c3c75389880e4e2287bc41f0db243dc65b5391883210fa023c2a120920b2c023864304ad4e3e0208256a71b4064432922d07ca41f29c5c2a1265621a43cc907ca7131e3480f820506624552787c6671e1d4e1e1999154a70b0ffc0b18204995732ac97352a382c64a8a9c1c7d926cf105c21e507d884241f29b1c7690a75351620e8d449d230ccc748535d8f7e1e6a99fd33f18820e8c585533f873a0e54580533ba67631041cf8c5ea6770e541cc8c4aa6470e7c7d45303884a0c2c22852ff90c21d7467952fd8bba086a97ac01d001e0362373c6e71e3d49760ae8dc8a4b717b495e903f0049474e6bc932301b5470e28984850a65456e1fb82b48d0b1a14289513395ae01fc5c850f180120612840c35300960d426bcc0130012036a668c5dd0842086a651c421194529ce01e918a945f10846684105a0da0412409c4111aa107269bb8041069d04160e48d7f020a43c2322c18f14e504160e4842b08120eac229873f081207241d5842b08a6404c18d8105145e07e436e864510261bf41c3481383f234cc4094d5182e6484495c4a2f881207241d5842b0636041497a8d79245a35443c5925b06a5072684081c9145e43c6082810b062643c2655d043195542061dc81c886cb0e6c94341c9a1020d940e447d589e21f5485b5081839210cc204933a85af10f480d930883930b5c0e481050216420487983131e1143ce9818c5f267e2c5216bc1c9020a0b5c5dc8b9115ae0e7483dc6131e410b5e0e4810520f60b5c9ae8b0a85af07242048425089e0b5c6078b2103260e7403f8eb51bde3c844b592fe8683179481f42d7881210942299339020a0724227907b080a43cc911869923a605f416b8341047605b40be8105021644cc8ad935d11c144ce1f282f3238644cc10885b10b661fb2899c3e505e6082485491330fda199c2f2911118150b5e082907b03f20bd4085925d05ae040c1f885b51b8549760fc810b24ba08442d885b30fda0a6441a525d81b60a9c05983f10b7a1fb28e9c1050216082c6a585b10b6648441f291d30fd9488e9608d6310d1474e87c870926a11fb63f682f2a0f741ec61150f3820a042c06e93670c26397a83dc10b15ee2f7c9b191d2839343cc83d922319022f0c2ee8c5f083a07228e5c6131eb107269118105185a4ae40b9810b210207240c7821b0f321edc80f932724ba339283dd0f3257202e40b98411020a109422782f50c264bf48e58ba120f62e4297ecc3d181e41ee2028727108a3c8442f828b20f5472e08581c9031e10842ee821b0f321e7480f886f0b26472c65b90b71845472e85b8c38839307c42d2803d0392028a879c10525ea43cc6bc85dd020a472c65b859316fe359c61c51cb883a0414434886f0f1a1e7410d819f0b26472a92dd25b26e62d4a92dc40725f943c6840925a8c8b19148784d518d8610ac18d81051af235449168b5310ae45522aec2dd0ab949ae361926a9af335e461e537390ae42da840d08126e630b29c0c19703262f3a961d2c305d94dfe0dc9296a6fb4dbc42b46458c8a1a3a9b9c2f917f9)))) (q (q (q (ReplayFast.packedGroup 6 0x4572a22cd1104fe3462a21c3c10e4d47ae02c802b03aa023241bc065106d33e638f8cf88097012c8f54da58272029a654cd251926125c68f4ca5994a32a424e8da48f5f0fb41f182ea84cb1ebc132457ba28e15ec03c539b8e3e1c74232939aa88300a408d808aa87f12fc2be81e7109950f6330826f03ee40ac1bc4f8580d63e122bac6010ae950ee3198495221150e6206820a81230cc40484ee79bd20a341408ee6a86f10642eb90b28d171c6c34554358bae0a12a19c7df286320142fb542f82ba32e4a16d06314d94e5621493949ed7178c21382249c073dac13e82711c0550ae2488476a853019c0505159805209e48ac4cd5805a3352a13c05704f2022a381c6fb0e063c9aa12c35b263d508e7758efd04e637baa10c2891c91507e21a8224a83b4cac434541b8f1a32e2851c5d70bf2428c6615101881a44027b4cf691c02388c1388e0c9ed3506c144827d1ed1506e7bb82731f1d1e8e2ea87a2a83304e405450f1802a43c2a0bc40927ce114a0dac4270369505621183b3089d504e0c99411883a0adaa07ccb90dbe086aa06ccf30dbe20ca9d3c317274d502e17f9360a8130fec17f928526c1501e35a875b1055501617f843aa5334a343649298a6f7108410f532d84a2094c00486110afd46d61d7932c9b6b10746da4a73826629ca662c16b236920b62088cc4849300dc12446c1881620b2350c10326f50c9619286c085531a8415448238842208a974c3fb0ef549e62ee92e88edb104c93c463f8c7e1db2852c5d5214a17daa01c57d27e150061a89187069d4ffe2018206a7fb17542eb8b92a7f72ec465b8bc4a7f302642fb41a79416274c5099339128105de1dd817682d305a40d353f78baa175c2e98bd0a7eb106441953f3a16e2a029f8c077091d384e70985f8a7df175c3c5878d2032209c10e81170bf135766ae8474a7db175485953eb87f242ca9f4c611091d1e8e3d185f8a7cf0f741e983508037006c00680daa7c71b442b14c9f846a4f8a64dcc9f193543be2de85c50a113c4620490ee9b2f10446cb4d8b9bda3c441408efa9adb07ec6b64ccd8806333264fcc9f051e0a4c6c54e05a306110a1b7c36f1c094f961fc8206a7c708e4165530587f64c129b4c29521f30164684453da6d243e20d3c53d034d4f86677879510c642da9efd0b714b94f7684384730e9a192c1aa53db9c0e11d2939c41b24e54f662ea841b07f642c26aec04f1ab9157e20182f70abd382e4aa82fd12c51f4e2ea87d29c0f10440be804904150dbe1b78e0b04f60a447034e0b86de382c13b8e20a7af1044922835306a208d48c153d587f64c029e9ca5d19de292a9e8c0bf16494f3e5cc8cef1655487e324921e834f0c740d353198c224c62373c6e71dd54f0e2f5873b086a16041124db3881e36ca8d3d2d31695369e3238da6a1f700fc87d80a4a0ef01b47c2c0410145384e83b821a856f175c15b821a867b0d0c19e4e118e360c6c8d34d5d881e01240268d5c9c0b38447c08f85052a3812708d3c31c2609fc70853c3850209f47d2539d891e18742a05379863a05a40a95365882207e4869d04b21a60fc299fd035088149ce1fd9272a5ef175c10e47478bae10643a342198bae086294dd0b7125529be1d2839b14dd1496040852509514a4e2e9856a9b47004c6d1507d90ca4064150830d085641f293fc5cf19c547de36f8d44a26733bc82193609ee710b43f5486d883610645e947c781fa219a3dac3d30e6d075e835806103ae10343da9253151d1ef69bc886c8f6b49440eb840d24a61ef2195c2b106561ed23dec1d700c229e4542823f081a490c3098f7c866b0b3c025927683af49fc187926f03ae0cd460c927f0fd2315c9b28c41175a4c342ee8b0126121e7443780ff253642b219ad27f03ae0c3c19a926f16010cd60eb8b5d080649fc3f48c5726ca31045d693090f321e3497b41d7a6ca49fc3f4933f03ae303c5c18bd318da4c341ca83350f8e1ef49378b208f7b0c5c0c987bd06cd1f1e12d842525251ef60ad83ff23e61f1a19ad26f181e30f411f8c6d062e0e543f48bd3261a2e0c1ff8cc71642109407f815b03260cd49ce87bc83af4cfc93781d715864d945b3831716860e5419b93a716fa16245bf41d7a4a24cfc93791f7267e4d9493f87e922664f0c7b981d717414f0e7b98c22a3ef4cfc9b2927f0fd249bc5f98b9107fe2b9c0ad91f72611075e0eb8af6a703184c7dc50c1861e02a2195c7bb0656217c8604f73847e0bec7b95365a67e4d761d980a8a67f0c3c93fc06114b241b493f839101520bd41858061151e29e4542823f2677415c42f87bb018e0aca93fc06114d22a3c52c8a79156a4cec54d81d7148e49449ae41d7862e056c99f927f04e6075a99dc06124a24cea9aeca8f14f22a1411f83bd27854cfe18b83ff02b64c249ae8334a4ff10840c9927ea6772a3c53c8a85047e0ecc9e147e98bda109c3f4527fa4fe4c2298dd2ff20ad4c2e0d782670715490e34b922f041544ce99f8beb15ce0e5c5f950f582ea084a813d02721e944062e78210a04f4e04880501da6762fcc5f5839317f9137e06a817104150b8e21a931b05e2071a0a7c40d09be0ee43be840d09be10d42f7822506f6219c07081f90e36053c17183f09b5b08ec010801703860e3a35fc5eb09f2115a0a7c14f0d7e0c9a030d06b00c135c61ff9242998f) (ReplayFast.packedGroup 6 0x3f6c79e4257933e07a6798832903d2185c00884630b2616942ce870f144e283c50e8eff04ae151c1998eec9e630eec4e2499f803200442d280a3133d3bfe23284631d7e3cc479e84950ad23d343808f5c933f164c513859d143a14d42d28a0f114e267c4fd81550c2e18a423181f1031e3bfc0d5894d0832176ca2d810504361e6c3ac856d0da61b246fd8fdb892e3cc277fc155004600648368d8e933f3bfc0aa86250c2e1a34a1c80b919b2287423185a5141e11ac28c8fdb09e214cc40180d310be42dc4cf5043a0860812a3dc31b07560d4aa3cc3fb260d51de18d83ab08460e12a3ac427256951ce1dc92b6a8db11947a09471092a3d42a2ed0630bf5242e48580c71321515650e815d11c1514e6ff82731e0d248604c8920a31b10042ea93f891e74cdca1148ed904e407c946487d87f60264a29892111e621f48c68303272223b2a29c31b002207e4208817326ee0d3c67c82e4a36b10bc8da544b8ba64fe29cac51f0bf14a562ea9294a6d3219480f89a525824a6a905c6250c2e119c234868d1a6237042e4413d8032004409e52058182397a4d2d0b7134943be2e6809912153c362bf90c89dff026448d4e81884e482a709c099120d35861db8f109a5f0f7c1644d1d8cfe3cb23d3c08f06be1e9c1d348a188d627ba42ac5b1088520de0c9819712911b1e2f593948b6f1194231945c8a8b175c20e8e1284131c2431286170a8a08242b3c68d1ea9151638a85ff0ace283c2db8827203e1c9c85b83fb0a8a27a22dbc5fb0bee147c9b188968acf189430b846309c711ac27145458c4a185c231868d1e5e11ac82989908413082431286170a8a151c3468e868a8b189430b846309c71a3479742098b4a124436385430e2a1c4437e85b70b6a189430f861708ca008c00c801108c606241048f291e663cbc78c8f2d106e1a549028efe8413150c01180110b4a062410484910d8e1c5438886fd0bfe189430f86170c521514271856710ae42dc4cd868d1ac1159e2ff8591144e1bf4312861708ca1a3479d8d2f1eae397c2b3885489c7164438a871109c6228468e44e38a8a17dc4128827203e1c9c1e387b309c634726b0c5b70b6a187c23280191e763d5c7a58f21106e48147814d1d8c4a185c346846508c63cbc79d8f451e963c8426893691bf1221621890228bff026444294531a3a167c4b7890b0b9a35842328d250bfd35864b7846508ce11a42ef85c919f23434877850b05ce0b7c6888d151a4709bc7b34d1d92de221423384691a86167c48585cd1a39347e2ef8d609a3b177c2e4496f88ca347204cc465013225bc68ecd1d1d02347c69184931a4d3a062328d25092a51c46964d1f8bfe51b46934d1d88c6347c79a8d1d0bfd25be04c84910c3e185c23280190022118ca2a9471117625bc68f8f291e563cb424e8df11d023c342fd88270f1a407c65c9155006251cc0e681ef03ce3c6475b87cd1dfe028c8e7931f02723bb41ad8f0b2896422aa39c01900220292786c96f08c61194794809928aa51c4796849d1be23cac248801900223c34a2d81391e16029478dc46303de3c64148897c9e1b25bc23184651e520264a388f2d093a37c41008329108e287478d8f0d1cfd3c6e011801103d6060a786c15b0b3a2382740c96f08c61194794809928aa51c4796849d1be23cac248801900221c3472b878d0f2a04d44138863229202842fd91551cfe07bca2d83311e3125be04c896f092a51c431286170d1a3d2a4b7c09909221194a2a8f3728e23ce47a084a31be6119400c80110e2a1c2478d8f3d014602948a081390b3a3a047868547052225baa38c4910c3e185c33f546f88ca118ca378f2909323cb2a37c493093e3ce2a36c46508c63cd42498f409c67128c719546793a632e2a2ecfc51f8212547e646b1904e17ea331d28324e916563ad86b081331654a33945d28aa0264100946d28de3a0c2d28662a8df28740ae85a511c151b6a33945d0b2a2874423945b0a5a0262a2ed4551a4f514c6938d290bfe3d222cac0990b2a5172a35c30f202551a6204831b07563302a2ed46728ba515404c86250c2e14b43468f44a8cf515ca2a85faa8c714b4a315247817e491a2ffc6030bfe40faa31c46508ce17b4a3154658f1e202c2a5546381fa142aa30c40908a9517e45085f6a8b3106c21e54558c4a185c346945528b151769dd88a6a8b7229c08289c4a8b3118c7975457a656209a450c5d30bae174428a846508ce252428580fd0a522282a2ac4e724654d8e2eb85d512821f1c5094099880e02649b1889693a71e5443192748133515404c84070c4a185c34693f90e4e34c4507885710c21d74677899113a6284ca2b86031eb1274e4328cb713a641f49208940a8af1c6c2f0903ea8ab02642038a0b0b1a4fe4507409988ca119c2e8809928ae282c2c68a0f0bae5152a2bc5d108ca119c2ed94559282142c07e93bb112d026604c8a0f28a718146a094528133145420380990bf5514e30285fd0c02350c81f5233a46649d2656c13519591a1e341868705dd2d060af815b168151465f48b3902ba2b72a27c053022a129404542c7846e18bc1638011239d436602a90d8a89b10346644859828a2162a25c28705063c7a428c04f19f221449035449880e411493a5447896a421a67cccf91a6541de0f780a4897712ec09c9076a2071714881405f80be)) (q (ReplayFast.packedGroup 6 0x187c00c8f0c9b7f03fc28648f98e4e49d420288f89b5310348d946918c4a185c3488f450bfe1474094412d8022007c09680da8c77189430b869519f211942318da91aa636646e087110e2a1c246dc8d8d1b7e0cbc31d425f87da097a68ec499094a38a2676c5ff025132a6216822493573e0413a8fa4926324c485c89aa914322844f44a238762414a21cc43927e9272e4e5928d144528ce3648eae91c3517467944fd9c6213f471c488581f6221244bc40b24f51fce2738e5e8f071cf4303450b8832502a27ec4951c8512e641b81da88ff4b4c4ab42e18e0a114a031d12b00c50996a0385fa80c713f4232846700c6177c28580ff04ca006400885a30b3e028417085211a4d0b8644b851911c1099630f861709721c442cf90ef2415097e67c82ca80c713f40318711025214747a44063825214743c186250c2e1a3427e8a3308ca3ff43a286fd0e121c5417080631f323fd47f28fc70cc20194875835f04ca1fca031c46508c643fc0318fd31fd23f0c7cb863306be09fc90990dd04bd0b8630f86250252185c34684fd14661a6423280190022119c17382dd05c2142c88185bf0ba217cc654840b0123473c16540639c9a118c7cf8f8b1f2a3e7431986b901223a4c68e8d0908fe016403185651c1233b47624d1d8c2e0044148828b1f0634747774e4d8c2e00447b3827504f609fc7778fa31a3b0c2c12a4783825213f429194711a3a1bf438a84fd11c2124400c8011224a45043c14d1d88ca118c7ee8feb092a3fda27ec4fd1a3a1804302920a9a3b347483681290a2a1a642fd8ca91c4b49446c9c71520a53476094851520da17ec413901f104a13f434c8d1d1aaa280a68ec46508ce429c93c841b127932b62ea85d712a532a64129369104d2f6667c83ed07b60c2c1654a3388ca119c2f681090a15289e20692bb0e26494a50ec40d089d276e6c08826926f4fd480d9300906f20dc4ed8195126d283e96988f893f7067c761499b87f250da4a4d45f0bf52456231946d1e69242e4cd85a50b26189430f861708ca0044231801f0d1a252448a873f24de19fc18880df1cbe3cec7978f4b092a242a48ac0991c2624544e2c3fb2895252631286170d1a266c3e385a50b3a164c48d89c507f62784a25894893c3175c3abc7571aa9271623189e913de11ac797491b8852246a4cdc5a50be214cc2f5846508ce1a9c284497d8212219a470c46508c6238471d8495129b1274715491b8e7e4b22470c46508c63f4c7198fe48f0711942318f371d723c747a18f2b1e8e3a0c0a281d10f05229e401882a85c70b8ca0f475f8ebe4fd2314d0af0879179e84c88268b6f33e48e745678cee1ada2b1c6c91d1108263648ef4825304a4312861f0c2e18a404c891b04120fec200840513f62714a2d899b01a60c443468e871b264732104c6250c2e158c104868d0e4e3d6442b873f061e219404c891b081a11942338a33282a278465b8a270fd2179493c894c841327ec10485670b3a23841d092850ac6026448d86250c3e185c314844105fe49fc4cd45678652189430b8629143a1b4c36485668413158c39389c50b6e23844fd80991236218c3f0947913c208244168a1c8413271443187e113f616dc470947913c20c6c1d780991236229c4e289fb0b6e2384a3c89e10132246c31286170d1a35d41d7801904ae08247b9910484131c6c0fc85e72176082481f48a7882204a4312861706a61a343848eac8b6f026448d81290c4a185c0b98c990d1e3a1a2b1c8a728b60ca409486250c2e008c008868d0a423a1c7a285330b4a166c0c444e3832639ca0f4d27520aa4b02094c019002207a4094891b09c6347405244e383d204a448d945512fa158c271846508c612742518f288ac704a448d81e928aa118c4be84651be637c424a84e38b36283a094c4e303d223842b185cf143a057ca2d897d0ce61194231852d0252135a271c5630b9e2874312861708c6138c507456383d223840aa8bd902aa46444fd897d0ce607a4470846308d2158c2cd8ca90e1e1c2450789c5074216da4beccad003207a44be8011013d32b64be81e9003200440528cad123634760f4859b28a932b64be8d1d025305540f488e1143a057c4e2841108ca00642338d4b041616c465681289a3b004400c897d03d2166c0524ca988c611a42e793e292fb32a44be4bd9943a057c5ec4ca983d223840aa846308d232a4453807f1a3a246c712815f143a173c2b1870b1bed3896654945a9a3b07a4470815b28b532a60f488e102aa185c01180190022118c68e870b0e2e32a471281cf010a283c2cd8591099e2874a2a815f12362714208835506a6095418d80d3038e393476584e71d9d32a60f488e102aa32a2712c7170e16187c30b84631c4a386c2a38a1d0b3619fa68ecdf703d223840ea81cf010a283c2cd8591143a057c4e28f1f0046006438a83af038e3b8a654d31307460e744fd89c5133e27825eccd4b1389267e204947a917710d49764257863610bc5ec41e984ae164c2d2859d144e283c50e81e903ce22eca37899f0a8e3bfc384946c933f118c7968f2b1e3604e478548bb88ca118c38587011dfe151c75b8f290ad23cca0f4c59d143a169450781e912fa11942318ca90c3e185c00c80111a3a151c4cf870b1b6e22ec8e791109a3b187c30b846508c63ca46f8849d1a39267e23284631bf6) (ReplayFast.packedGroup 6 0x1c7c4568d4307da0f8c17487090dfa511467c808f086e34446868d1919ae34fc49e805d0f4d023e17a8709120e33e41f483db06a20f8c37e8387288a1c6c6888d0d1a32335c69f8d3b045e195c49e805d06be1ae40478c3f1352310c3d49305210a1f9c3ec91e7048a0a743db8033105d1d7e449871f115a51146a18d111a321d7c37e8d3e93231c241a8496f9a4a126469448ad912625bc2e285bd115a0b746ca48ad9a86224c38f896f0ce60f6c1f1871b089e22b464d874519f20fa41ed88931a861c241a8871f0c0a168c2c68597194a2b8c6018c01194e2f9a4c6c535253122b61f1889307b6113c6a1806b0e361d142d180a5007a22b46994981808611d24b7c3e907c619c4a01857a81d3045c0744965a0aa330a4abc39326cd254e18680a29293228449ec93d1a311c7e6a187111a590d2638f834892830e6c16b493d865e34ea490c667263d245602b8cd4921704cc897490799f218d43188d5691cf0aac30948d18c321a32456ccf907da0f6c64748a199f23432449c7151a8521f609a933c8ebf0f8c1f486d5070e431a316c41907f2081c3c693ef249518961d089368c3f0c2429490b28c2f08fc15945ff8022033c89045a19d6a37bc0e78e7c88cf2d04a284465802219249944003a27e000c86d4463801a446a0d3cf2f0a8e3d52094cd8b025237dc13c8f0082530a4c13d8dea80470e7c17b8440802317fc09480231216004209ec3ad23b1007e18184408023004441285ff025241b46568cce8023008c00885ff0252007c43292950daa4064231900b031e164c20d906d195a04f423281a7076a47649e489b705ea0fd485844658b4a008a231c13d20da008c2d28940878b1aac253434187ea4a3a09ec5ff0c49007e00f85ff0252008c2ce8957104e407c49089cb1932269200fc02320da254c2c98a2d0bfe04a400884190b3a0adc0cf89e7076a255c41887e1104e407c43e89ca8023008c2d2801f2256280c0118011127a10842d181290b3a164c4fa846508c61f4c15b856911423ca2008c75f0021018e07d92ee8033202c4004011827a04a400f80230022242c5014011803e008c008859313e9004600f834100c624f4210813d025207e4011861f0c2e119400c80112672273c15b87d3076a063c2b486d5071634947a091cf0e2226444b24063803e008c2c989f5027a04a44a4882510ca018a09ec023003e16844b789e880c732dc8be89ce8047008c0948d27004604a4031813c8683007c70940998fae4c02011c0990be20f1400f80190022118c45688d1120e224c0fc912b140617544ab8825104e4064432901f0682008c2da85cf13de4a3496989b1131a119c2c880a113d2228404085331c55119e00f8a0313ea32dc17289ce8683018c23284670a2a239c2844023915a44ac00f895710561dd441290191406175404c890703f217c49698745131a008c6a1834080470a8400f83c51126234431680230032004448a809f12ca0c1c03f8125024e32d407180b924b5239e2f285ed122922b650983c5225622b44738bd912ae20c43f08441074a26025ecc3031301284e4ed8c9c92af018c232846712ad282e64e90af0121255e2fb85fb0ba2145428449318a5217ea495d1a5104d249e150830d05dd235e1fa88d6922b007c4688a03127a24c44fa475f8bda1d7a46bc3a1087922fe218923c8ebf018c232846701fa144a2adc5e911090f162ad912b078a189600f87451229156e4b783c599da007c2ad89e928c6007c8958a03127a108403184650a5a143407183c48ab744ac23284670ab632b431288d71426250445f8515199e1d7c4128a0b0bca49e245fc06308ca36fa312c46500c614b46df455b8bda221209ec5151a3d02461fc9458803f024400f806324c9024600f830b027a007c20580630c4a187c30b801900220c2c150855b0d1a2f6404846918bf2429c41383c11ac518ee2f58512825b108c0964583875642422adc4250616416223fc0d3059111a60c9854484b317549ca401f803e24aa096c3ab23a1007e2ff81292256189430b868f04b2103423f86910a2a008c00c8011003e04b418780db124e50e40c483b905b641b412a809f1ed2255a096c5ff04b2103423f869100c6119401180190022119c23494150ab614cc3f481c10c76144c09694390312169c1dc91650b0518ee2f285a68ab71034348855b0a5a249a2adc25908fe1a440118011025a50e40c484b987723c4212cc40d03f218ec2e7903f1b824644670869120be04b409b80110c2e09640aa85ff0252174423f86910a2a008c00c87e90bca216c2fc8825105240643c4855b117e505425c48bfa5a622fa6e0c5cf081a007c6e14931884220ca41bd4531df112e6498883709723afc1978eb093573d8c4d58283050e09bc7c649ab935609c4866447fa0da11fa507c7111ec124ae89586910a2a17fc09489210baa24aa23fc3bd2256004430b825508fe1a4428a85ff0252187c4ab8a0f0b4a19fa507c019002226468d5911092af255c9fe92d292570264507492780c6119400f8dbd1b8511fe187847e8e6b10a439a48f981fe0bb223fc6910a5a1a4428a85ff025211fc4c8936325a511fe34885150bfe04a43f4847f10be21843ad88050bf2175c49589270cee0bec35b447f8d2217fc3f481290c2e187c33f801104aa145494d85d708fe37046d488f89b83))) (q (q (ReplayFast.packedGroup 6 0x150422183db082642a42e44dcb9c9a042c83580210b46003c0c186210c32005c31585970b1a167c3698dcf091e028423c8e4f1b9a372c74486c91365393e4f58dd91371373e2d18dcf11b1393631086191c9a167c33f42e3802e00842f182e29c9b042c2d1800f002e027c11b8235065d37a66bd89ac865f3b9c6f48f0104e63bc2196cef91e4e0cb41974e2b8f1a407c9c493bc9bd70e4c6f54e298c4e1864709c413193f1a3464f4e09846e08ec8934e05934e37be1cc895a9bdb0e7c4774deba6564e0a44ec89d10f25034210841d115228b44464dd9921a329450f43698db20da265fc4190836253a649c317254506f611b823b085a06f4377838e9467106c4c9cc9325190cbe19790de85af08dc6e78a330e7a0b5c42389ad125a271c20c85dd1966503c1c88993031e06544d3914513790b5e47d890311d2247494683f50742106416b940910ae23fc83e88f49467373c30c862b0a861b4c010800f030632fc51988fa997f37644d6892d0fc61e2c3c690190fb24fd44de8cbf134e4c2483589c6997f10645168cbf138e0e440484dd98d92186431585430da63aba6e7c8c1108e22ba6e6c15d02be23ea6e5c2351bd6057c6e580811105372e6e88dcf1b9612546ea87170e1637341978dd89bd7222c47d808124b937066e08deb1d42128474e4deb892e126c74f4dc19ba2373c2498dd29b2b443c3878dee9a7706c48a24cbf846e28b48a289c7031e4bf265ec4172891324e43187e111ad264e4c98397072623324c9c8c1073626b24c1c00f004208ec11a8351069e1b440c244d38216134c4c1899312aa0ecc4c483031bd637b445e807f1b29264e69d89549307134c11c823b046a264c6e08983197e393c65e8e551c0a258c2118c9307e223bc204895b065e4652702c4d31326260c72a8dc1046e08ec17e842b070e381447792e70f1a1f6498286eb12fd381611a8e4f197e18640078239002e18ac00e893d12b60e8419788b71cc24b5c3694c9383f2324a6e0c99309a6042c69dc00f003a036c11b82351c9e39441388e549327134c0858983197e32f44c982f91bd63814189499389a6260c08583b312c60bf41898e529307042c007801d01b5134e26980c112a9134e05c810b046e003c00b823509a64cdc6d9809f25724b5c0608982841308fc10449838c3218ac36981f91306264c1cf86c9131234ec649c423081a412a269c0c10216003c00b8dc109a637b404f88bd00fe324c6488d951c0b108c224904a9b2b003c00b809f05ea36526f6c10b07620c4a6e0c10b1b820c1c6f5c2371df608d47748237219209cc88b8dec9b8308dc11a8eeb1dfa09bc7844db3818202fc47a44d3821608dc0078017046a1b9ca1191bd01463c6426984e71e3936561898dec9b1722bc05e88bc86d30c5c1b44d7388560a8417781f908260fc4190832308ca033406a80249ac7030405f8b549abf175c9fc4d579aae378c76781d51ce9355e6ab8dd303a63a5a6abc1d1039e387a3e7c2ef0f9e0ba26a7c105155534e69d8882481b30c6c992871d19f2097c1b683508027004c00480d89a6f4d7c65c4bdb97b6086a696c31b252d34a618d83ad06a5349e2d6854a9a4b065415b4d1f886203ec1104d118d321432686c41923dd33fe28f9436802310c400847838bc21e0a3bbc7770249089e36a822699d710342e6922719d6110a676c5ed0fcf408c03787e699d73dac6008cda99af0fe405e925727fd1196150846499ab0a84493830d08cb0ba482484650591040e15080cd02064af2664c5e10e8210a439b4cb387f2410c0484cad82aa506a652c41b19370fd46b9434999f2345412f8d0d06920a1c69640118bc641040088224858b106c3e942b985720b141f8409b801e005c26a80a2812b026c04a8024991f09e48f64c01815e01140084be7a0462f661e9821095c7186c1d7831b0c3a18443d74a2d8dd632ca240c0530901280e341866904c504567a38e6d022a37f24fac74b07820a124f7c3fb060a4e420b2c85710c240643ae821d1972059438649e9a06a51e24f3c5350ba615b24e7c3e907b633e41a786d28023004481249cb802251320dac011036926de0088e04936300449eb49a9802236ca4d2c011248925be00890d2927b00449b24907802243ea456c0112305224e008936c85a70044169424d80220932367c0110d9d20be008937082030044080468b80221a2a076c01101d90fae00883ea82f700440bd47e780223322370c0110dc11f3e008932886db00441b647af8022357a3d3c0111a9d05e600881788ebf004483a40d18022034238fc0111a7118be00890e284c70044317402580220092046c65700ae18d4144802d0e3e098c3af808d072e4704909475f8c6a446238fc6570c6a0a248b343e3805e125c86c43a780ae486448a429d875e4242122c55903c6423a047cd430dfa023c3af88930e3e22b4a228d4319f20f6c1f183e9070e091414e8d11074e019c8a0834f19d6343468c93151a7d0e9e65285070f5d0a766a18605112622b438f875f011e09141f183db0e36113c3a2424587d20f8c1c3944519f20f6c38d870906a2241c12286050e8a34446868d191a7e34ec27f8437045e195c49e835f0d7234dc1d389a918861a6c3f387ce848b344438483e907c60e1c68c8d3b12de34a403984a5192604bca1f914919fe1f34675408f9126) (ReplayFast.packedGroup 6 0x37bc65e4209a50a4d9a0c5c6190c561b4c1c287b5031626e4199820911824034a17878d137a1f6441394790bee269c2eb81bd12590cce4f0892d0ede269c20b83f9066610f4a198a0b0ba6271c45d89bc86672784496876f1c09062e010800f0316211c19988ae8edf08dc11d83b50edd22be10488d9201a326c3c68419082e209c4a189d514da06f450a4333908e22bc4b6839f116639f41cf82351dd60e7c199826f267e433a459c237046a3d947488f90915f211c1c883b5197a27523dac6190c561b4c010800f0316037c1c28237046a270450c86c902c63a3c74a8eaf12f20e7c13a8e990e263aaa06fc58d01bd1be682b82ff267d157e2c780de89c71064a0441a7861221d20c2c3f90fc21e549808cb91166056c4964107847608d48a740df81be10dc0d3873d0bc2168c08387b509c5041e0078021046a168c2cb8185020d138e4c1800f004208ec11a85970e1e2932083c7050df20d5206fc4e3083610dc0d380df0722168c4c1840f070a08d42af88af074a255466b888324820e6c491810712c122be45e82f7116d157e93993050d861f64656835489c7037c2d188e3074a25fa083c5dd08360fe411b823b020e138c1e986d5265d138e11b823b046a231a06fc38501be10dc0d383bb07f208d44578cbf0abe28a44a785db09c623340c78bda89c710dc0d383bb09c5233611a8437034e0eec1fc8237269a4f9c36188cc918f0e2c1c3818f07a6086c1a7879902aa47ca457c437034e0eec93084e3886e069c11a855f197a278a06fc437034e0e14310862b09c61bcc1d78983081e22bc4d080c701bd22be21b81a7070a08d42af40df9306103c007801d01be39522afc41b07f222ba271c437034e138c1c2855f081e10dc0d388e911c6231c51448e9883623a2463c9e3032e34dc11d823502aa05741ab86d1143d157e21b81a709c60e141fc855f11f6490465f88c711c626844bf88ff129d231e21e87d710ca32dc4638937126523fe17b843891f723ec20d83f9087a1f5c4328cb7130e335c44648fb93c626844548417195523a61fc823b046a23348618cb28abf10dc0d384e3070a27644cb8971082e157a457c8cd24d632ca271c237075e37ec1c54385923a05dc1fd8d9d115e0e944774177870a23fc271823502ee0fec474841711f60e4c94348e9846a05dc47d8393086e069c48b88ef05ea105c181887905c623a42eb8bdb033e162448848f5834e1d12271c90d070a23fc20b823b046a138c36186c911f60eec1a8840f281223d2271c38511fe0fec39288630fc2105c48e84e30875247618288ee89c70e64477438587f610dc11b83b51a7624441c28917123a138a1c2c237076a34ec488823b0ede23a42ed841907f608d41c2890d02ee23ec4c9818f12cd264e11b823b220d259e20c8ded17b50e162ed8237047608d42fb82b7104e063c80f83850e4a4a341e986c306a223ea48ec237076a34ec488823b046a069c2078177069e0d4448681550d864b8a271c8f5046e08ec1da876f11d2176c20c83fb09c6245c85882f711dd138e11b823b076a1dbc4748437034e46d448e84e310ae219466186d51c11138e11b8437034e46d448e88f504760ed43b788e9046a339436193e7020d0f2617184e2866f264c1e4833691a70c5c19b48cda4b210f244ec18f0ad9138e20c841712650b8e11b82390862138a104c2e304122362171cdcd05c626e244cc5d70d2b10149fc42d7884a0b5c31386190d1e34ca227c3b9089d158e831870c85af000416b904a89c703ec17442d785ae189c30c84e30ac61a3c78945638c4e186411b826f0d1e3c0a271c2350c4e18643478ef285af255420693e111dd0b461de809e841323040b188ae8383069c3a182d124da167c0e085a30c3218ac11a85970da60b5c46088bd11b2082445b42d78042003c0c186190c561b4c16b88d30c32003c00b8491010a029423c89b285af186431586d312da256c5a0856285a307040d385a30c32003c00b80210c560b4420681830b2e167c36980a111a611e44d982d70102226216bc00f003a035c0108183118221d44578d8b1c962362168c5a3001e00842cb82d7031249f20e0c1c1101a39320e0c1a7081607043138619047208d497a868d05a10b5e01085a3001e060c0d3874324be186400b862b046a165c2c6859f0da6234c0e3847901423dac4d98a05034e1d0c2d1888b10ea227443f41c1834e102c31386190622327a0d3c5a3034e165c46689ad0c32003c010862b0da606246ca89ea834f168c3138619001e00843158235038217340d385970da6062422184130d2a3a1c77983331ea9069e0e089670b46222c40685970c4e186400780210c561b4c0c489b921121a540d38e868383259c2d18619001e008431581830b2e1b4c6e78899038223ec4dc815d24820b5a0e0c1c102be0b8e0ad890c8383005c0108e890d92376439e8a2d05c607044ea84e31285226644588791132056c2b14dfb846e005c010823b03864d4c0e34dcb90be218c3dd87e122b60f2c21d4a0581023d7c46049b3846a37c46e4910f1bf6151c4dc48d3801e00840c486190c561b4c46989b3140a36560af856292cf372c08585a3046e003c00b8021046a165c2cf871103120284197896312b6259c45b83a1010236526e5c10b1b9639362ef85cd0b1a07e42d1800f004218ac2cb81891086)) (q (ReplayFast.packedGroup 6 0x1abc032c0651eb5021e02b80131e7e09bc0438f4f011647b466e8f5b0a0e39b2045c7a92052421404591fb0922398c81c8f56810f004c79f84b30c82199402b826f03ee39b427d85071e8e3d6c08f91ed0f5a2104a0187671d16021c76041f780263cfc2598665005a500c760825d0e2e3c92073c0131e7e09bc0fb83791eae0aac2668f4f2296039c7ad8f47094223a2266c05704de128c30690290115039e00980e71e7d07de02b87a10f4a40a43b391ed09023d6c250806589f23d1a019c4f91eb5004e0098d23092200cc6fe802d0936125c7a38f33098a19042648e631d16046438b8dfd1e4a07544108d351eb500ce69180130cc2019413784cd1e6600ec2498f470066445c79281f70f5242148f3896c83ef47b40fb8f5b09fe39b2266c4cd0025091e27f8f5a8263239c7ab40139e9e04c47a7866104de124424e8499092a37f47a38f330066004c02180a323f6019c3d08e6d205207da009cf4f1cc604c4248849d092a37f47998033007a028c0098d7923fe173c20985590885022e01686350ec21e840458301048d04c631a826f0e9100ce330826f026a04c47318e6d055e00cc0fb943d0f523ccc84284cd103e3d3a4b6c70b1eb9259e08f88e9922a4384474495d80d6010415d495992d63d5a4a7c6a91eb51cc611182210b622f621edc5591b4d0db60068009038d0d26020916a8377101417f8d9c81b310ac18681bb05420ba4133825f1ae6249c06c894f0d3200041f8840b0692490451a836d25de19144ac873115c22b741ed8ae692b32cf44ac8b428e631cc45f28beb12b3106c8524731994a33cc5fe942d17f519165f68b45181e3034574942d19e50f6e20d85d527650db63e3834988560c340dd82a105d2099c4a7825f00020fc42058d73124e036434c834917122f9459e929117fe35645ff836d15c210842ee818f07121b5439888690f1a4e142ce8bf886db10842ee815b281a503c3228bfa86930d24948842b061a06ec15082e904ce253c12f800107e20fcc6b9836d26b62d121b6c30d085606ec15082e9124e0364133894f0d320db420c835b1ab24b04916886f10e21e2c3eb879d12b225743868cb9012228bc0568145006207441d4805b232d0db620c842b061a0a84174892701b22fb44238c9b18121674574434988560c340dd82a105d2099c12f8d73124e0364591830d05422e1c21581bb05d2099c4a789270d324a445c9841b194a21c4563872f196217645c7425f861a0f6c1a483db08561c7466a80b9061a097c49382a105d20db467c847f01b225249198b38929f10ac1ea83210646034466a40d9881e03624a1cd810f31212614a88488e6710bc39946cf875e1b3a3b6cc990ed924ce38e89ce857333e415c462587ea1892496ccf9240d24762049474922f07ec81b4911893e38ca486c05722b123fe1cb93a691f733e48b148e980ae323a471c40b2605160e211858284af0ebc12b405f8932017a46cc5dd26f50b361ef82cc91a31cf451646438c864e3a12fc3db04bd233667c8d52917733e46ad47af88561eba45bc3ff270d22ce6d191d28d9f10ac367463f90963572314c411136d05ee1d7817a857733e415d455f99c24f6a1f6c63d0c7d0cf667c833c87d710748e143c987664052166c3ed07d506f69e487d6834f10a439f82f0831718a42fb4185885622320b2c8cd05ea05940c2818b037a08d411c847f12060b3480880b90e1a1e544318de8831722441838962830b233417a8177881622ea0b2c8cd02ca06141008177086e08e411a82f524ea21843ae870d01720b24207818b19e6069a0c2c6270c320bd4709838482ef08e411a82f508fe0e1417a83f902ee0c1446882e3124505de17a8235047211fc18288b707360e844b0818512b5059646682f511c6059411a823908fe05da10cc43307e1059617a82350472238c23f82e3060a08dc99588bb0abe1e641e9840f05d2059407188d904320f24459421985ea0b8c11b823b076a441c4918979031e0862471c3050612220a46cc3f91bd523469dc930088ff104c23f48cd85ea0b5c4c4830512a9231e35591ee918306f47ac48bd8d1e3d6245dc6270c32327a459c93325ee2772457c48f0a1921ce18b84868f7b08dc11a871321911ed68238f0482230fe420c85d7133610fc08891528edf106c9f647699c160c0c17c89888ecb178439c46d38aa215da1c7c44708661d12199c963124623bc4bc851d133508ae11b823504550cbe3de92c084570cbc38988f2837b189c468418b82ca26b20c2c40f075e260a0c1c399087900861c28165046e003c0108235030a062c0e6815b193636ec0c18e791cf6106413789228317062c2c48185046e08ec0de86eb085e36b41da8386837b062c0de859d11c506f60b28385030a32fc1fc928510e24a5436a83f9046e10f41c89389073e0e2c3cc818f2016248a0c2c165070a0fe43b7842d037a0614942822b0daa0ccc471841b10e24a52199cca519e650b4514422b846e08ec1c3838f0722063c04888e302b634da0c2c76f085a05941c283f9046e08ec375838707221d943f08795088233cc18288b682cb062c06f83851382515c1fc87690666150c806927510e608dc1158857203206140e683b50ede34ec49689bd0832175c10e900b00b6066c0b2418590ae406443188c114da26f40de892d030a07448054333934e) (q (ReplayFast.packedGroup 6 0x3bda027c02b1e0a01e42be806b228e013c77b80411f0a0d2483b80ff01b204f4128404f80563c1403591411d16451c03c857d00763c540278e63007a41dc79291d923c9013e5078f4f00063ccc35584e700c900ee0158f05006b29cc35082d9228e0d6c16d8e6d00f215940358237141e3d3c8b8857d1d163b040a2805b006a3c942bd81d10642068401287810082421485f8ef6806b29cc73180ad00063ccc01a845b1a7a25748978ef7021608b43a7402b941e3d3c0158ef7007609ec06d403b80763cfc027910d1cd9013e7ab8a0f1e9e00ac77b896b00a63c5201dc02b1dee3d5c4b58f15141e022c7a74037809e3d1a015ca0f1e9e09d401b883d005500de0018f330076283c7a78275210a04c440f402b80064664799402980063ccc5078f4f04ea46da009d0eb1e7d000e0018dfd099600da001c003002613247a74013806e130c7a380131e0a0164027401380261d9c41f8281006e124400185611eba18c49094013806e124403d80291dee24542618f4700260452014c0290056000a014c2810cae00dc24880031e4a00a40468f151dee015c02a8e63057a0d347ae86371076432c24890eb09623cfa02bc657006e1244052800280ab015c248944100a900a601b84911e4a0a5400180ab1cc600a47828657011a243477b87672406017a02ac4c31e8d00a602c8f150526015479f8655006e12440558e630052046486d40ab80060f6c7ab40a58ece158402fc83f0c6e3d7202cc113006e130c08f4055806e12bc7a3894f006e12bc7a382dd009f1abc78a4037a3e2000a015c64f0095000e5078f4f00063c540158f2500b200dc14a828b04fe37f477b8f050086193c12a806b12a500de01b8f3f00b2013c760805500563c940018f15141e3d3c745805f1eba21243e68dfd1e0a010c16e918b010f3d6c09c811e80bf016401b8f3f00563c945078f4f1d1640b42ab8dfd0af212748f58d871ded016601b8f3f00563c945078f4f1d1612442658dfd052a0164074404f809e01565078f4f0c6a18c477b805f1eb9013e01b8f3f00563c945078f4f1d1621248b78dfc806f12c408b84b100563c940018f15141e3d3c74580370516013c6fe8043205a3d7402a8ec10f9a0744782908b0ce2509202ad0c5280604e4334894f1e8d013e027802b1e4a283c7a780551e0a0974046405580563c9474581d5141e3d3c85f87a10efe12c466f80791d82159402a81450a220682027c0031e2a283c08d8f4e8057000c78a8a0f1e9e046c0018f15141e3d3c7458d3d014a3c140fb8dfd015600ac77b804f0c9e24b415d8d6b1e7e01c403a8e63093a39b476082dd021a073c04340ab814a3c140fb8dfd141e3d3c14680aa83ef010c26581ef22d502ae055870f1eb902ae0018f15014a3c145078f4f1d1609243d0877f0156091c248849d1e7e419c8a38079226e3b02055ce8b0492421441e8a0f23723d3a052ca0f1e9e3a2c11781f71dee09d413080a51bfa015c19280491cc61c3c7ae82490f421e943b3944122be3d1c736919d01550c960fb8ef7141e3d3c13a82610c6a3a2c1928f5d0eaa0922192c64b0aae4222052ce8b006e000c78a8043099640b48b981ef22de029448589691eba39b476080511cc60924056885884c307dc77b80031e2a283c7a7825d048f37f4021824684bb283c7a7827500ae12947a3825d0f4240a4130425d9d1609247ae84bd1ead091e24881ef014a36940368f4709323cfa0fbc0031e2a013c1ae8f56823f1aa47a3411b8cae194c782811385ba3d6a074d16123d5036e4ac8f14805b0a44016405f8aae15e2001c0031cda283c7a780538d5e3d1c35582468007283c7a78053000637f426380e88007014c24880031dee283c7a782871d1600dc24087631eae4214323881f0556417406d405380063bdc5078f4f00be37f40298f572072398c68986af0d5612747a38f5b09f23cfa02fc04322ea3d5a001ce8b000600c408940038c9e013c69e80031bfa017c03588510b6e3cfc3358f5b210e124489e81139cc61b2c7ab405f800637f45078f4f1e0a33743d687f1288e3cfc02f8f47098e421a001c64f009e283c7a78e8b02260a4c08d81d5039e3c9476080031e0a33743d687672856509a001c37720ce01d42bf8f3f0ca21274001411ba10e046c79f84af01d1046e8438491052648743b090cb00a6457208bd0871ded021e89a8f5a805b41dc792401380263c540168e63015e04ac6788f56805b00b46fe84a502360e9a016c0131e2a019c09784cb2389004e0098f3f005a37f40438f33098207dc7a740e98d5e3d1a073c4f901b71aac7ad4087810e036c7a34087810e39b40098f3f0d5a141c7ad40db810e39b400980ab89f63cfa043c0131e7e00b46fe806d010e398c01e80ab0216045c8dd8f46815700b46fe80871cc600f402e80131e7e01b413780db1e8e1abc7a780e704ba0de43d0876b01d202ac7ab8f6102ca18f43838a03064a0092073cf470d5a3d6a06dc02d1bfa021c731803d00ba004c79f826f09f204d47ad865b23da1ea484283790556036c05587aa810f01740098f3f04de47843d0902909ce47b4032402d80263cfc01680871e66047c2508f4709f6039c736411f83ee3d3c0438f33005a015c0098f3f04de039c73684fb1e8e047c4b38cf51eb60976155914b1ead039e08980e683ef004c79f808b8d56) (ReplayFast.packedGroup 6 0x2302045c20b041a0f4c010c5b104490076007823b003a02344b180a51106035c68a808b01be026c4bc841712c2134c48b80208117003c0468963014a220c06b8d150136105420b808b0155029600e800f05c5026e0468963003a029404d91ee81af0bf40b2401d9246003c00e896302ee0b5a00ec419003902ae2698960814b0aac0b291ee803b0fec0078235281225540b28e291dd210fc477801d0fb1023600782d7011a38a405c923311dd026e007876905c6220a046c00f047208d48a182d680af416c02b8fa104e6390202bc28d04ea3832027d0b92036402200ed01f0f1a415c65c88b722aa25540aa895b0d86041a007c00f0039010607e8be6803b01043138619061a22f2007c041061e0104007804f047608d447a84110e2a2642007c00f0082007407e896301be219c3a2401d801e0bd400e404f81fe023200ec96301be0cca007c0410c4e186411b809b014a003c188844b088e1a3c69880572095003e055800e802f3d143f98f2e801f0104027812f011a026c83680a50c4e186411b82350d1e1d140e08057001e1c249f3400f846e003c11c8017003a0bcc49e869901be24e448181e913fd02ae1868040814b1c5404dc04f046e08d4052809b1df10296310861909aa19fa04dcf5104ea3c1a046c237047210cc88e408b83f2104c82540878a524b4a02fd06f251901560c793548083017c02a8041010e017c02093bb0709017e460805f00aa010431386190d1a022c29086051e89022e20981f90e8a1c6c1c7904a810f4eec481406588661d9202fc055062501662948f4880ab0154205800f003a103406b844b008236cc7324057919a35a41388d8c80ab109431386190d1a34cc698904a8083010402a8891088a1124226888300ae35048254057846e003c00b8d6f117609cc1688cb480ab01041c882f500a6105c20d8419111a22a443f8867225a17bc16f837b213d014e1fd92868083220c029889107f60bd411a83130082104c207838511160e7c715916c8083014c02a889100ae016402088a12095016631086190c5608ec11a88bb1ef203b41cc818480af014c02a83131122015c793805300aa2244189805700823464825404187f610ac2188433111a21fc1c788a91282037c02081c080af08dc11d8235073e0e64138888b111a0d4470482e50dea35ba02ac237046a342c68782711a2d014e029844b088e015444588830616189c30c868f110e08fc69888cd20950156223844b0c4e186411b800f0472005c00e830b0d1e34c44b788cd1b1a35a4138888280a7014c20493c480a7220c4458237046a014c7c98f7904ea09cc7e6809b1c4d014e11b800f002e08d47018395013e2234912840d065a21e2027c237046a08ac41b40419f4e21d201dd01910ca33449448cc2807304a43898f171bfe09e4783403787f6250201acbfd171215145f740338cee020c256402d84962692015c37f06fa0fc2014c235054e0092009c05b015a1d3a001c0031e66283c7a780130922125424f84a31e7e3d1c6fe802900663c5401a84bb0f6900a65078f4f00063ccc00984a31bfa127c7a384951e7e13e47ad802b1dee12ec014402b80563c94009849100063ccc5078f4f093e3d1c24a8f3f005a128c6fe803703ce07ac7608e8b217e1e8481491dd1e0a00d40198f14806f00ac79280130922000c7998a0f1e9e127c7a384951e7e00b42518dfd00da00cc78a803502723c148a480a11d16003485f87a120524774760857d09f6216a019ca0f1e9e000c7998013093e3d1c24a80e71e7d00ae5078f4f00063ccc00984a31bfa127c7a384951e7e13e47ad849103de3694014c6ab1e29004e0018f3300523c540098f4709ce3d5c8d08e62802700ac25b80031e66004c6fe8033141e014c7a7402f90aa0892014ca0f1e9e1aac7ad86af1e8e13fc5078f4f00561abc7a384b71e7e19540018f33002637f4017803323fa39b2009c0131e2a283c7a786af1e8e134401540139eae25ac77b80371eb60b747828029005612fc0094037941e3d3c01c802a806700ac5078f4f1eae00cc7ad80371bfa00e635484d11e8d00de01c8f05141e3d3c69e8d3f05260a541468f151e4a00dc77b4039941e3d3c140827504f637f477b896b1e2900ce5078f4f00663c5401c8f05050209d46fe896b1ded00e601982dd1e2900ce5078f4f1a7a34fc149827b050e0a446fe8f051dee3c9402085c304d900ae0158dfd006634fc69e8a0f1e9e0a4c78a82951e4a0a04782828d1dee3d5c01bc649057e094c1a191e28067000c7998a0f1e9e18cc01986790076046c01b403380aa3cfc0018f33005637f40178a0f1e9e20fc3b38033009e3d1a019cf570072398c0018f33005637f4017883f0ece015479f91a1006500e60018f33005637f441f876700aa3cfc273915f00723d1a02ac0031e6600ac6fe8a0f21f23d3a029d0f91e7d013ea278e6d0a0e253a01dc0031e66283c7a78633221219e40168f3e807313ec736403389f63c542408e6c805b283c7a78653006500ae0158f0500d64504745802d00763cfc5078f4f00063ccca1d883d0fca00e47ae87091ec100b60158f05141e3d3c0168ef7050e0a2c78a8f2505ba3d6c0f78da5023d00b60158f0500d6283c7a78041009e00b478a404f9f0a283c7a782dd010d00ee0158f0500d6283c7a7803b1e2a013c143802d0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc13d819511c909ee0208165017e08042ed8237033e2794211818f03e60a441d8922507aa0da41c4423783e60b5a100c5db03e601041b48cc8817f0b840b282630082116c230845d08be080405f895119921b54274832d0ffa1b24407892f0ae24b340cb88b4817f0594148826300820b84213827b046e1fa496288ab139202fc1c292391ae109ee0208cdb0b3e11641bd84ff04c6117479b420185c2059413180410a86167c22d845d0402336c13d89e508b20dec3f484ff111e3f4c05f884b23fe399a13dc16500824984972823785c20aec472420182ca01044a889350bc24e5a0b2c04105c2116c23081650bb209ec0f98247100e08041d3834d0a9615240c786d902aa058c3618f6b126a267c497420182ca1764170827b03e608dc3cc82470f160a44020859f084220cc10088d51a8a4e144e892af1369080613d842102ca176417081f3046e1e644198247100e1fd410082630082116c230845d09520e9c1a6854b00f6063c0cf86d502aa0f6c1de81f084f705942ec804105c2116c230827b03ea0dfc3fe8801101e202c22285cd232205542a544458082118422e88eb113a3daa1bfc26308b6117c274427b82ca17641bf4165808216342228913095e16340208165128e07d491480b904c6116c230845f04f5111622281f306ff098c1bf44458b1a101c170829104c601042ee89470fd2247444f89bf017e058c91f838485231d0c020426380821d0c28a858d0b3e146450482911422098c2c6859f141217642e689090b461112148c58d0b3e14645048515008233248a886d50b9a24240f9834d0bb624fc3f4829084c7181c2f185d100820b8422d846108ba168c2228263232210340aa925f0a96201c40782470ad607d436c893484c723ac13188b0888b010417081f3088a0d3416b84230766497c36a818f2731111622d846108be07cc40c834d10161b642a5815d11910f6e02082e1116223240b1812d11850da636a834c82f7107c36c856b0eb221aa020c04102f6168c467417b808205ec48282bb05c1091e230845f0bb21eca0bdc2e108b61184222817b055620420bdc58d008227cc0bd8a010bb2118422e82470ada24ec0c781970bc60f6a0bdc44505c2010422d846106d224ec896886702f6262c202854b1016217439344458b9a0b84020815502be352c4d743698b1a010413a89f285c30104222859705c10d36230845d06990b862d188db0b1a167c503836914420b84487874108b207cc50b88d113ae065c16b85db128a336c7b5891d06f6213427f836d1376061c23a815b1b810b861b4840d0b2e2884664874108520b821b4c041088a111c1b481650b2e243a1b4c4ad088e12bc3a1846108ba12cc4a288eb19c2103466c892f24be22d449a8197083e0da43e5856c8967168c25944bb8b9a4452259c421095a111c257826d0b2e236a256c58d095912be2c685d90bba244c0b28946895b165c50b44478b46111c0f9858d0b2e285c46d85d9095a25147b5818f05ad12b62ec8481884209b61368832888f0104222c59713d90f6e65489cc874f176416b438f89d600642a5438588b6117c05f84ea86ff116c230845f24910b7e20082de86fb21ec48287e911d50b5e230845d05ad0dee433850727850de62b681d1087900462098793019a110c06a801086ef116c230928d0d92435a1a6c23724010d262ee87b285c711d4239800927d109560fa846108be4b3c9ea4041808207d412a82e305b10cb622d846108be13a400c854885b3116c22f82d885c70b8c02084190b3e1464148880d2812263a171c59f00820cb448f82e310f60d2417f929111ed0d26686804085231464290889480830d242f182910b3e116c22f83fb0e4e0b8c42f880309d213bc28c80b9121222542e680408693167c22d845f127e146416c42918522167c1a18519127e490444a434388b6117c3314333861245fa196c419281207d4230845f25d247bc2ee83090666116c22f832c866722545089291131d0cb628c866285b30fec16c417b8b9a104c3c9817b08850a462908290864b0574a3287e285fb0c6c98842e387f60b7e22d845f0a420b66941872685af08dc408856c85a742dc168c85f100613ba15ec7eb10f50aee22d846102ba519465d42ab9012152a148c45b08be491c97c427b902e13aa13ac5db04c707d4230845f0ef2098a139c1f508c2117c2d7879f043509b63cd8759048d098e408824684c31ecc3fe84ee84ab177412a425d890a244a12ac46108be4ba2126d2551031091e230845d032a15b211dc07f0746077a11cc2391fc2125c7f74239894612747eb423788be11843bc4235880e0a12117d28d253221842d49430845b01cc427422b8262468c05b41f787ee50120f7ce1904fa3e220f5cd4f189d07061ee904c836b165442f41a18e7e1cd20c2c6830d09003e0078cec82f7003c6004095801e0252008c00f002105e60078ae282ef003c3f34165801e33aa098c00f0bfd04a600789ca823f003c0da411b801e4e6a08cc00f0c51045e0078906822b003c4564113801e224a086c00f05a5041e007824c8203003c36740e9801e20ba073c00f0201037e007817a81b7003c37040d7801e1eba068c00f0f4d02ae0078178814b003c3af409b801e0342046c00f0e3d00960078262803b0094007c01d001e23043de800f046e007411a89ab0e22) (ReplayFast.packedGroup 6 0x5d402088a513f209344ce80c1041d09360209079143601041bb82ba841f116c22f82d11aa905ee2ec846108ba05ea0bac0bf0082116c22f9439017205d4452820f0a4213aa107c04119b2286c22d84610ffa2004432880b0a921b0c364891b138628c44cf8cb713bd05d605f94390172116c22f85d30a3a13ac3ff88270be502fe0b98175008202fc0ba817108b6118422e845f0ba646c468d82ab1a4102fe1968a1a81170064045820f25ae0f541e980cf019202fc05c804108b6118422f824d129607d42ed8260849b174c0c482d2835f06940d78130817f3314078810d0441022e00c80bf0116059c0b8815508b6118413a854b100e203c169817300820cb40b9816702e2055422e89e7031e09341abc0f10e6109d60208a1b128a03c413a886713ae288436c807081170104230845d06ae286c4a285d305a6082c0458413031e26542b68815216d0d5e020836912960d5c020845b08c24ae410589c308261b244ce854921aa33921abc0cf01920d5a1b4c5d308c2117416992b90416104c1b488110ada063c0458377125d0da622d84611012407c2a486c9216e2612169c0b9019e032406982d306af043468f42d388b6117c169892885c3217c85b40bf817e0062155c4b108e902fe2ed81f508b6118422f80bf257203de05c8260817f176c0fa81890082286c05f89c281e303dc0784275a5de06ec078c0f1003909362308945253224ba05fc45b08c2117c364824c80330064458804111be174c230845d017e1b549498759105201042fb88de817f010446f80bf04ea01c447242758082237c22e8461017e4a4c40885d308b6117c3bc81f51b5e367c13a88b4817f02fc472804111be174c17082ab031e44b447242e18082237c2e9846108ba15b416b875903ea20a445a85f30f8e14a443b40bf8082237c2e9845b08c2117436c88c9017e236c1bb88c308220ebc170818f13ce2044404854b0a920554361928a85c30c6c02088df071210b4155c189116902fe02088df0ba620b446180bf119e00841cf88b8814b06ec21685cf0442408c0d985bb026208ac05241bb81ee4baa0c4c46108be05960fa91b0817f010446f882d118610042e9846108be108c05f88b503ea1dea05fc40d001d01c62e9846108ba4a4c1a68759079a21aa00cc1bb032a00644758197120210b43e0402187f601c200cc565017e174c0dd8019032a065c010818908b6118422f83fb236201c40b28d1b03a215646734189831e24ec4e6842d237d04a61fa83a100e3118422f818b079a46c2010c40d032a063c01084430b9e08044a24021831e0654010818900e225142e7927f20be24a405c845b0a3a1f52038c18f032a00840c4840d032e109c8c7822500e216c4094905f13ae04aca0a4021881a05fc02289450422109c010418982aa063c0ca81970ba606248c789451102338449785f710521e2411d89248313063c038812927962512038c18f002a01cc03882ab031251dc4eb42ab88b611742ac8f2884eb12c41bd41bb817e117423085d30ada1d6441485f6817f00640208919143602fc51881bb04ea252a0ddc0410bde10d40bb8413133a33844e1806f13f20e840dd40a5814a44ea13dc74500c102fe2ec8041017e12044a540bf808209ec05f88a484f7010467089c30802176493f899d04f627e420d83a1208a42da13dc5cf08b6118422e845f20be464421380b9019213bc05287fd01ee203c44e8220817f17b40208ce1138601bc4fc8d7711fe26744ef8413085a05da037c40d084e05da00cc04104ea02fc13d891912960aac00c82e11149006602080190b6216d4037832d86ee270a037c54323f2116c23084111c0e11ec19688070a9605541ab820b07ba0f94064806f12790cb62b28165048d0066020845b08c2117c65389c30822352c10881550172152c00c84ee85c3150c2b2804108b611840b28105048e270c403815f0a950aae15585650a86010422d845d1e5237c425f85a685570aac05f42bb820a270a155c5430aca05942ec845b08c2091c16b8807055509ee05f827b0a8615940b242ab839e152a148c06d27d243420b2c04108b6117469081651a3509ee123882514d908062138021232102fe13a80bf12a2010451885d308c211741bb820114da272436a8825101e15b40c7819713ca10b4131c3af23a102fe020846108ba02fc4a585d306ee29b44978825101e15b40c7819704ae24d20b2c4b10b4d02fe05f877d0daa0ddc0b2820188c21174949906514d902fe39f837708b6118405f854b1012209c5368165808205944e140bf86ee0104230845d08be02fc4d789c307f6174c2fb91b1104a20c41e6880f0fc20de205fc1650ba602fc2fb4165808204143e388a4817f118422e845f104a20c440787b30fc215b41e683c7031e065c0e8843d04ae2732020c0410b1a0a440b280bf040228ac4898cc9085208da100c0bf02ca098c02082e10402247c2e69229232202e40aa845b08c2117c1c74201852201046648429040208de38292a6840301041318cc90daa02fc170859f08b6118422e845f121213a419687fd10021b2440787f9101623f42b884a90a964b340e788b0817f02fc0b2858d145608dc170845b08c20aac100423780820b842c6815d02c6237496689be840302fc2c6859f1412098c22d845d0fee129c33b8972817f059405f85db0402)) (q (ReplayFast.packedGroup 6 0xb4213acb9f060209d2169cd67173e09ce39f925084bb4fdc5e8827304b90b46206926284eb1cfc13a42bd88521cfc95a42bb8636330215cc529046904962eb8425081a2c7c29480870bf230ec412882b05420c2c80c8775217231ac606830700fe049409380e3017242b4155d0490592119419182b884eb14a412e8b9f0ba2101495f845684e70c2c12c8827203e1c9c20084b9175509b62ea8529214617e436a882520323344984818f1842476460b8401286909862ea85290bf2209480c93090252308212ec087173d095625f850c849b1cfc9374247801a150211bd28528f105862189070809f013c8368a66809f05842eb8ab1025a013a107c74120d505860278161025a2ac2104c4290e8208dc66441ad85ea47ba0b0c1ad02c21cfc027416182c206b63ab8aa282c3013c0d6891b148a325c02785eb203242e40b041ad94ae05a620393f882c34ac454c414f884207d480c886506c60f42027c04f029e2a0c17d8a76829f2acc02782f502c22a34200814f054210940b2d3b1268105869a7814f829e2a8a094c3b32791013e559804f02522a34551842106e104a6094804f02c22ac49268743151a49445418a77245e4f1a0b0c04f151a100455985dd27f104a600c804f151a2acc210889b14ae0ffc0948aa3087e1f5c3ec90190f1a3344517900d27ca055c0b080128253295c559938b02d1013e5598165035a2ac47d38a450bba04a4551930507f625043eb8a9908560c6c027922c82533e9c52285dd269e2a0c202872710ae407c80c812921722a620d6cab3035a486c55141ad8bba4d3c34a8a828313179c667416594ae2acc0b28169a7c22a0a027c3af07720eec54c8aa3009e29120b2c0190842226c9a78aa307f210fc3eb87d920321e346688a2f0e1a403406181450025053e1828a76825b1cf483541298f3221a46618cd10daa063c09640418e86497a00cc041003214741a140af8d5a1cba020c04102ca28c405789f9083605a48f740af8082062446f80af003204a442b83bd20ae053a0c4c0af0082059451887e912961774210818904da28920c4c019008202bc3f4894b02ca28c421085dd025209cc3c5818f032633cc4ef89c30dde04b2057c041114a010408280ae825301040b28a3102521fa44a5417b8d8634a2089d081022505d61fc819f0bb62f6a0b4c041060a25ea0b2c1650032010487393e113390596020894b02ca176c96a8a2482cb0064020816513f2117c23081f30f661e2c65c841904e6063c42b87d7080e433c98083311386095c4ef839912f50596020873f01c310a4a3980e0829f414c4ce412983ea118422f834881ef104c069821281c31cfc0eb40af80820b7c4e1408b8802357a038d28d21aa153a010c3fb0836175430f401980e2008400c406f88024fe2010c5d508c2117c8d883c727f10066038802100320104512806f0722116c22e808b11be162c50d8377138604140b488a519324ae430981311e5e3cec24493dc8117010404589c306ee0382045c06f0082104408288a5011627e41d2897a81170e4495d406f808201bc4a585dd011609544fc408b8082022c2c988de81170104037894b0bba07d422d846108be022c07b943881170104037894b0bba07d4230845f02aa022c50d87b30f0a05540ef80410b0e2834042897a811717740fa846108be476c057406f808217a40458155025227e4669842700de237c1128a1b031e02bc3c381da8253106c045815500820fec21e87d9101202bc070c589143502be22d84610a95022e020808b13f24bcc4ef83fb0411022e2f4845b08ba3a042139439015e089408f80490afa3ca2038c0210032010404580e100e228940d389f880e34b544f9873f00e2053c4a340e18082038451282d90a32164450640e18a3a0b62045c019004228ac0208a3101c222ac28f845b08be022c05c84eb0ffe1ac2045c0e11156022c0aa820b2872104c5008d771345022e0208a3101c222ac28f845b08c2117c27488011006202c42f854b1442022c6aa8a0081c3010451880710ab6254205fc39b1a55022e04589510bd201ba045c04100e228c2010c0411232022c2ea846108be008405f80e102ca23aa070c21506f902fe01089050082246404585d50032244c22d846108ba117c8d885f7079a07d441590a511d61fec34c8cd31162149448481f511d6116c22e825d02123644261850c8043010448c808b0baa062447580191226118422f82c5236200841c880bf116204a41cd88fd05fa240205fc5e9035a40bc67d83611201022e48f897d11d6010448c80718bae062200cc45d011601c4482817511d6006448f912d10ce063c05f873f1b62141c0704019811605d4475801902f645f448041758116010448c85d303ea05d448f8247192d05d60458071120a10a40fa80411232174c00c80bf031e067c48083b1069a1b541c483d50e7e489205fc08b008224642e982d680e3022c02089190ba60624020808b123223ac05f891f00e21f7c4028c9c817f022c21a82bd01160104126891880e3022c47580411232006448f841b00e205ec36a890103560ed421691d111fa0fd421e839f11e1022e00c808b017e05d410785d304ea147422d845f0be64b4c4138261111109d62e9845b08be093428f85f325a6209c4c582618ffe104c96584ea849b174c230845f07f646c41e6861e841f) (ReplayFast.packedGroup 6 0x134e2eb85f9104a4064413901f098242e4266d0b71839132e2969270898f4b4c85b85ab246d13069698aee897f1d148e544b38baa4b4a244c3f7260d0fa60ae8c46879b0e64563433d882205f410540b7a0460f7c05b8be6851f31bc1b88c44845f0fec0c5405980b2083c1f440598b120fa49a7828f07d2109418582a100b208bc2ea906d0bee209441393b107990a3e0d383e883df07bc7d48f9304f2389a0f7c1ef051e1222165d08719960b2a177c2ef1da50b2619e82c880b317c42c885330966016225ec6e7097a09fc99844bd9de209c478044b39b260fa2258c1d31b9112be30891a8895b185430e867e894f3ebc7f986ab1ff1061624082cf030a1a32244c2771c1d12061678649059106fe13381bf228911ee0378b028477057c11d85f488cb1e246be43e987d24b548cf4461a86221ba22fc4070e4e2184402844488bb1a646a4445b86361bbc21583af036247441a990812179115e317917687d316441f444478836105c5dd44458a3a17ea221c41720750fae5d38bbf06e22b3a1f4c5f10a3a27da1f2c309080e1dba1a2c34514aa290c0ad8a8a84331c6c1508218879b407c1e643db883620949048830879b29949468a5e878f2a849468a88845f29245578a9102be2abc1178a90874f106c46b438f878e1de21c2c7770bf50dfe683863e86fb485c4d4437b99f24cca1bcce3b122225347e9437787360e84621437182be08ba11cc23909f902de2d980b6836306c409e436987ea255a135c0cd04d50d8e03693b481430fd41d08d9c80cf0284862806704450c7e1cb88d285df073c74d423ba14208ea16bc46b0bea229c278426b81aa0072121d06d17a109061208243038d03be077869d0ee619e20b3c15f03b5041e1d791d881cf0e8c0ee4069863e013c0168069060e0c045ee4069805a013c0348307181501a6073806904d6013a073c02d009e0c2402782d7005900be21882a108260bbc017810701ce04342e39022805f068c0b3802e86c318548bc402d805a0c7e2d18068805b013c016831f20da0d245e7431f805a0fec027906d063e4fdc088861e863f41b4016804f063e40ea196c1070b72059c8c4431f9afe0062177c41309bd083e1de9052805b083c01642c786163582107c069009e0b1c082806118a61cfc646820f1872359c5bf8cd9081a321c3648c0b248608fc77a92dd1de5083e1de842508160c2c93d8a1d179e4e2c5bf41c7838e083a163d06d00d20b1c027806904d614a483692ab27ee17e4413878d0a760cb2163c04f0a5209ac1de8cd9081a246c9fb804f0bf2209c415901f0eea0b1c85b8c33251a305a163c1732572484405c8d7900360c6c093807b1b1d09ae1de842508160c2c471927b143a1cfc9fb82b916620b445c0402d809e31f428f806927762dbc0fc906d1782175ca1a8ccf010e27d42008827105630ac0718c49203e1d6c15083bb02e61c8435a810323be1b0c34c8cf725be0f741f4831f005a0bbc17982bf04d60aa4163434d8e8649421a4c41920750d0e20d841718d5043e38e909280d3043c8368069025a013c81d8111883610645e8401988320442008c5cd0021004e00c80128647006441c40078032001a16fc0191035083e00c860e838f00643a94125a4d247bc34c84150e71043e0878b1300d2013c0e38743084a1034914924d254e494492f8455017205541dc8ae515ea2c2417a87b915fd043e09282df021e01a48368b31065a0c8c1078b80865b013c5a8861301ba4812191c42506160a849d888570e4e10049a78b5a85fb020428d42df824a013c9dd8b6e824b049403482d98e864f3213ac7430d450496034804f024a167c2908c710102165c6388c7708d63cac4258475008638f2092c04f0a5609d409282d7860e2fea092c04f0a5631c416b840102490b5e422867717f509d66388c7708d609d4169d1ff0e9a3dba13ac6051e69003e209800e84db42dc43088051261097604390b70b56217c40192ac838f4eec560411da35e0b940e3410fa776013a04fc5d5057101a6836804f00d2027c58e8c7d179e041420c8c5304f6235c3eb87c50cda35fc36a83eb18d1027e034804f013e04742eb810f04b909861cd8daa84bb013c034809f023a175c58985290bf2209480c90b91afe31720b2c5d7010d04966708c48823b2f0456a86a70cda41ac6bf8bb70dfe1bec1cd84171e46231c78f4111882e2eda04fc069009e4fdc088810f009e01a408893f718fe2c4c21087451a82350c29480870e9617e485190a71856038c41288270daa1a6480c878d203e3344984818f18ba2fec82782e500fe099c6248dff19e64a3404f8b6f058231da088d3f717822f441fd841b0c3d043e20c83fb0c3d01ae3168111021e04743a34069809e01a40358425179e04146298401191a0494150830b02c9049658e810518a630e40308d6706022dfc2068c0b24860e8c11f8ee9089a3baa035c73f00c101a6955825d0bae013c0348b1f0a52021c4118af480d3013c12e842504ea07e403482a10616049469c825880d3013c12e8275081a07e42eb81250842098429480870e96428c2fc90a704da2f7407186d5104a1a64226807f203237fc984934700d23084035904e84c3175c043826084eb013c13a905307660b44635852908d10b46294882284eb175c027808727762d4212ec04f04ba0b4c59882750616))) (q (q (ReplayFast.packedGroup 6 0x1406282f915b2284c56742f9834e03140028e25159214742598ad885af0bec11f8f708477183c96040c5800a0b5c28e80590476069c06242d7800a03140d3851d04764a44062c00505fa031428e80590475031617e85d7000a03143ab8b16818b147400282f9104a219466186d525821a6480c8a2f19a2063c41887e110561d6c3fd842102160bf42eb83db08ba0f14a0588cb160a06642c484cb16222c3c06282d6878b2194960869915de2bb402a85890996328c23e8af315e2110423583c488bb041c22e940b15c2132c17d8567161d11765778adb06822baa1edc2f9104a406451780e310ca4b0434c830d05da41f42ff42fd8bae00142f882fd00b214742fc83db104e20ac5248af90ffe1dd43ad845c87b7001417e80590bae17c42fc8825090a123217ec5d705fa14741ed92d315f10f6e2eb82fd269e11ea17ec51d05f22094413901f084a0c3c9d882a10bae189c969852a85f3175c667425d949235dc57c423b8bae17e44ed84c081df0fe41ed40d785f2185a002d2d50a3a035c002805901de2e8c12e8a6a81df001402c823b0baa17e4415875b0eea209c3ff87b708fe03046a383010566049c17e84ed02461ad435b863500fa1374077447f800a016411d85d50bf220ac3ad8059170a0c1c35b86770b222e6a11dc5d508fe17e206bc51d0bae001402c85f9104e20c480f87e109a6035c85b8c2f09522f8206bc5d70bf2209c80f90b700b2175c2fc85af104a406485c8c2517c20ecc0df84250bf220ac3ba8059060e01fc09380b90a0e1a840fc840d0b1230dc11d8c1b03ca0c6c08a86dd0c9a035a2d7c5d70bf216ae413901f0b29134e2eb85f9104a17c4002848500b212363098f4488bb030418084ed02461ad426c845c890b15c4299447f904e407c9ef446da5a62e12222c42b21d10d6e9698c24830b16bc7328a4b018e2972002c44513b600120b7c41301a60c34824868d021f104c15080d30901040e150847e81f34b4c5cb40058bce043c00292d51fb216245df85e501fe1474314805f08260a84069830d02062e9c0c2820b091a0452079c17f02de03cc07c801c821f175c6678827203e3554087851d0bce134c002810f0bce104c15080d3061a412424085d7104a406485c851d0d1a1a0c374858918c2316c412901900aa334423e848506b63162087c5d7199e043c20c85d7000a209441890190fc2402c10e88d7031e038c15586ef020e502c2548bd4855710ac0fc84130542034c18682ab124d0d6e41587fb104e20243ff846c851f185c062c0c50025043e2eb80050bce0a3c6678827203e14742eb81f925a6043c1ad8c2f08220ebc237ce1125b21ccc374410f885607e420982a101a60c34087904909021f3c39380e307821d2a1d3c4130542034c18682c108fe49dc824428f8bae179c66786ef0bae209480c907d19a2063c2c48591020e0a3c28b835ba5a6098e0378c10800b179c002826306b6276c96a8ccf074e175459a43a7999e16ac2ea8ba30a22031c28e923a86b74f3c831863684c7175c1ad8ccf0832175c4128827106240643c687e12172402c46b818f08de18ac131850b1691098e377826323b10d6e2eb8ccf0bae515c34a8b4a84c70e441d7930107ee2d1a002c5e704c60e9c96a8637000a32742a789e91775001607f810b0aca17c41ad86ef00061d1473780050ee2207464e860a8c6f333c318d2d51fb10e9e96a82630c620e9c41887e128ae51e459443a78c62098c18685e710621f84413901f0be21d142a7932b1a860e9c9928b268c63209c13185e70c65098e2f392d50bae333c31886ef04c518ce9958b2a8c63175c4128827106240643c687e1217218c4805846f27aa0e9459d4631a6562d82131c42b104a209c418901920fa1e343f0862f0832402c46b818f08de098c5af462fa6562dca316c417281518ae20c88d70a162d1a314d2d31731179e212830f0bce189e83486218e2a287219ac30f0669186617d8f12866b0a8419a460f8d32132e07f84ca8593034c16445ffa28e015228dc825104e40643c690b90a3517a634c88f88bcf069c18785e70bd22cd42ea851d27f24b4c2a4934f164917a60d385d70bd2325c80c90b90bfe0ecc9e4869516a917fe34a8b488bd3175c0d3842505424d3c2f485eb80de2d7a2f4c5d72762325a2f3c1a727c2178c2f38ba30baa05a22f3c5e3034e4d3c0b485d50ad64bfc5d745e3880e357a2e3c825104e40643c690b919e6310a275c3ab09d5170e05c82c88b6f33bc0638790866b1034069847f066a50e22d7c58b1cc916a687e820a8b4f4b4c53f4595a16e2a1a2c5c0c127a1161e85b8ba28af714b47a24571890a0152292c52515b115ae6bd8bae8ac32da4a098ac48a93101c2a4454fa4ea2cd22a4c401164d14ae93a8ab68a4b2cd44708bae8a372da46778c248a232e8c6778b3480ab219480c85e524f2334466185c100a9141e6b18a5b018e2a1a27ec1d1125513be1808d4c82eb10740ba40338a4e00ca19bc3a1066d0dee0fc93be86970d2c1bd44478832111a25ac05900d10a4625a8290857b102415e44eb86163c420bcc42b02f10b2682982a1084a0c2c000840b059113a61fb8dca89cf10645ed4467839a119a26fc15b281d12a61828d6488df0fe480681d1260111b623584a909d2073c69341c788de11b40e34145828a004a26ac06f15f9) (ReplayFast.packedGroup 6 0x34607c81d90822001402880dd00d2044c12c882510ca32dc413901f0a3e07e4068848525e218a4266842d06360ebc36e937f020242041a9835108fe26c20ecc00500a20374034811301a24bc428f811d25a6147c242862904b220a43c48bd700fe0e8c17e411da5a63042089c0d1000a014406e92f10bee209c80f93f281f30344002805101ba4bc42fb88270f1a03e428f809f234d03e65408cef14a50346002805101ba01a424292f101a207e407c851f0226049c23484310bda0424650811d0d321a4208ec2a105e61fb403a85c50239049e0fc80de8227001402880dd00d24bc424280d101f209644128865196e209c80f81131af630fa089c0d1000a014406e92f100d2121407c8259104e407c0898d7b17c9044e150800500d2121407c8113085a096441487890a3e104c0fc807f021232840c781b9036607641358155042616d4183802b273e0992089c259104e407c03484851af62e9a07cc1f914c614742f98825104e219480f8cb71526037c1e3800f885a003a068c00500a20374034848525e217dc412882710ca1e3465b80d120da001406e809f091903465298a63152633cc0fd80df151100a621683af0636485c20781fb054a03448e881b30372063c03f81d902aa4a2c1a786d11266092c0148d6c81cf0ebc15d40dd80a217c406e80e701f2147c3098f451eb214cc38884b7098613447a58f3b1e5e01f46fc40f981ce001403485d30b5617da073c00501f201a4100934f0ba617dc4148789024e063403f816101ce044c1d18c42824f174c093818d80de2fb2093c51f0ba617dc4158775081a01fc17c941505ea049c1c280b901c6063482f42f98ba617dc413901f0a5615aa073c07f02c22eec621819501cd0806002806903be4d3c54841df8ba601ba0b0c19708b903e600280f90a3e058428381df17022d542e992d283bf01a42b18a6c824f01fc183812682c303e425a851f0ba617d4413878d269e14ec2f540f9800a296c0c4804e81bb014406e906d01f1044e10081de81f30584089851f000a01a42ea85f7104a219465b88290f12121420681f901f2108c1d982f906361b74080928b21020d440aa834b054e26c494b818f03b201fc23642f98a3e4b4c0378b94840f118c03a910526ed05868368160840307740aa818f0401058600280690baa17dc4128865196e12149a7816100de2e920b0c30b02531034a0a41138baa001403485f7104e407c242811320da4f7a089c00500d217542fb882510ca32dc242810720da298206ec05102c217542fb8827203e037428f932b216e293a06ec051030a17542fb882510ca32dc413901f02c203740948207013e130496983b30e4e01bc39083f3168e1b0c65086a10636044a103c5f7104e1e342d392d305f251a452741618a3a04a418585d50be620944328827203e175439383c10e5e1a640b04185800a01a2094c5d5000a17c403484850bee209c3c6812901ba4f4c0c2851f0b16396c3888e5d0a66130c26884b71cae371472c807d80fe01f46844129800a01a42ea85f7104a219465b8485020e12cc9dd8a60820f0ecc8294051800a04a4083820725e214741ad805125a630ba028d2f118fe347c0c787eb07a63dcc63080fd0a3a17cc413901f1012209440789fd01a649fc1c7820b18f616b426d84dd0e4e1c840aa91691a0a152c1e186c500a21b6c3a881c6871f407c93f8c7b0e4e14d41c7435b800a04a4083820725e231fc2958bc4840f1fa400293f7040e14742f98827203e0cd42c3941306b5041e00284fd020e41b4234c5d50a3a0a3c24285f317624d0c412428f978211a462e410789fa04a40028f730baa1474083848501fe0aac314419185f6185a083c51d0baa042c5e089f10842428c667874b0daa209441390190f6e41f46688c2b031e06445fd82fb020e0a3c62444fd82521fa42ea82070a3a333c412901910ca13f42428cb7066a03e227ec51d0baa001419a84fd25a62e7a27ec51d0baa42e49698c20866b0b2419a4207881a13f20c4d45714d904a6836800527ee04a40c485f7040e18bc4134207a7ee17dc413901f0a22153c2fb88270f1a34942b0851b0b8e0f042e182068a234fdc2fb88270f1a14ac288851d0622404c292452b8bee209c110d01f288634920c4d3f718fe2e045e88ccf031220944138c3b20321e3418890b919e631ac8098c54825300149fb8129090a08842fb8633104d088628e822089fb0c3ca0a4129a7ee04a42468bc10312333c6158825203241f485c8c5c82534fdc09484fd282605a45b24129a7ee04a427ec169166104a61878ccf02522092110c5f3104a2194413901f090a088493a84b2844317cc413901f061e404c2a4872683c3088c0f0813a814b10b481182210b620292276c0fb26d6347a052c1bb014a06cc0988843027600fc10644d3a7c230aa260d2d3169112ce2428cb7165112365b98b6f165612162108d2487df31aca098bd0849f4f8461d41bf81be0fbc99241b78a4617ea012c6ef085607e420883af02f20c6c0f28107037e1b7401281b702021934127801d06a211fe153834a84c31064130418b87f2175c20c85f7031613f415b445d80fe0e740ee42b585f60ad20b3c39702cd0f6e3168a3e818b0bfc06243c5a4ea2d5a17ed3af03b90016836800485f3293c6798a7c800b4b5400240c587ee44cc1e585b6800b)) (q (ReplayFast.packedGroup 6 0x2c4a0edc1db1ee62b3a0edccd1145e330c960818f01c61b5434c852f0b3e413c286858d00f105de04883fb08361c9ca0491ef10ae218c17a88650fc210f41c8817703b6156c0f041db883650241fd872710ae47bc17a88630fc210f41c8817703b6203457681671591076e56b8167161505de7b993c915ae2034564409181222c8458b8ac524ea4eec4318a490fc2490456c89ef15d1024604881db02ee2c5455e927527c2215c577907d24822b3a0bbc3fb08361c9c8f7885710c60bd418287e1087a0e447b993c9158d02460bb809116422c5c58684172076490452440918122076e0ed8201883640ec8f7818d860a28e2048c177031a49d4048885710ca07860f08cb724822c2a0f0d241163906369208ac2812302442c68b14812349d443187e1012216348794177831a05dc0f08b17158a2924223833283c3078451f93bb157507860b381db94824eec55e417782ee06320ccd33902ce2c4a0c6cacf15b2106c8f78185860a2b1a0bbc177161a2c1421091ef060a2b7a0bbc41d02ee2c5c8f7830515d105de085816711962af493a923310ae030c80c8cd1145e0664009416787f648346aa41619aaa2c52078c33d01e1047620692528227102492f40dd88521bac92f83b3273103460cb819517610296364854c80fb1e744379374805301f46c2802901a201f400280a481a30014014807d138a51e46bf87570bae2eda052c7c7014901f601480050be20344085851f00fa037408980690ba617d4412882710521f14407901f0f12059c08486a7194219b46bf818f0daa22cc26685731a0a058423e850d0a6612447b3836b072e04746cb8bf882cf0014068810b022601a406e816682274aac01440f9882605da06ec02921ce01f6068810b00fa061428f85d30bea209c80f878d104a203c01480f91af614ec5d38b2b19c22efc29a8d7f01ba19b203ec18d0a3e042c01485f10c261cfc7fe85330d7e133c26884c31fe2400c724807d1fc5037636a856f176103460688029000a044c0f080dc82cf174c2fb8827203e42dc2e9816916950376089816701a200a400280dd082208042e985f7104e407c0ed831b075e095c10391b484032f0444c8c2a81bb03742e985f7104e1e3411093ce83b3065c0ca8a608227044c0b3c0d1005200140b381d903c307842e985f7104e407c3e393f283c31f1c02741d983b2174c2fb8827203e03440b380291afe076e26690b728262e620ecc0d102ce0014624808b1781059e01486130e7e3d6206ec4d316dd034600280dd01a2044c0b381d900d22a4c2e981970bee2094413882b10521f1480f875b0f12147439383c1078629c41ce81dd06ce0a0413c86b683b307e401482a108660c34087816f0d16186c83f416781a2044c00281d9252200a2089c2bd0051034606e8029000a063406884130226174c2fb88290f124a445498a89032e504c0b38a63154205de21a85ef02ed044e068804f0226034c209912d24fe0db42d441138a3a0a3a068c11301a10636139802881bb00a438d800501ba13ac17281f9031a0766034818914a5063638d830d2649049e2fb8827203e1c8207cc5d30a55037601480dd024e06342e985f7104a406407c82ab074e038c07d8d0307d50636002804f18920e9c1b88c76824f104c09341138ba617dc413901f0225049e18580010432414c1ba866c81f301bc54440dd81ba174c2fb8827203e049c08940dd8052001406e80f8824f4b8401441139af60f1206ec04f0fd2034662480d101b903e602780f9199e17442eb9397178103e6413878d01ba102c188873f053503765b78cf3189101461538444805300a40288005021602964e2806880a303740288029000a029407c81130ba617dc412883120321f849fa906d174612245dd411398d630ec1cd83f7068631ac21e87d72032325412140f9822603e208cc43109d9044e089811900d22a742e9839b045d046620980d30232174c69285f7105220c43c487e1024e4d24671820b0b6205540b680f106ae07840c782f503b640241d28bf4824f51e45dd411981a6104c63583ef07364d24105947902aa05b43ed846506ad03e6089837701f1044e20a8417088e2a74150830d09d903e607c85d3045d03e60278c5524fe0cdc64440a581ba014401480050226029407c85d30bee20944139019203e4fd42ca81190b0d03e60278c3b01f20464a198126823303ec44281bb1a3e16c42dd81b304560462093c11126c20bdc60640a5800a00a402880dd0226049c2e985f7104a209c4189019203e1f849fa80a515222a1c0118a7a814b161c07d80a505ea11041d2818c824f044c0278c3b18aa049c7b98110824f4a7c46b4113824e044c2e985f7104a40649fa8827203e07646bd8a9083b30aac07d856a8227013c07c85f710621f842548c0c81f33dcc9fb40dd80a200a406e851f0bf6209c418878d0fc24be400f8b4481bb0144014800501ba03e44e2802881f3093c5c040dd81ba27145c08c6b07f208da06ec0dd138a0c6c0278b8103162f4421682a1122e0c3407d88bf05d216f412f82290cd6425206ec0dd0ba617dc41887e10be212a432240dd98aa2e0467980d18f2a218c6bd401f874a007a028ca130053001402880dd00d24bc40688aa70a3e17d44148789104e407c96987271af630bc1e08c4d1a4a2f140148c6102c22ffa014c02917fd) (q (ReplayFast.packedGroup 6 0x1e3480f87fb1972072c2a38b85006616945cd426da5aa01a20e5d15519ca2c920c2c19f09cd02b60e580ad00ea0a32028c1ff00a102b68888db700ea072c2bf800d23ad001e13682eb061a06fc13682eb25220bf4136832905d60c34014840f054241b4002800727ee034c0b782cf0c361a0c83f8415015a1d5c17740ad959e47bc0c28ace80b71a7c83f4007800a016c05682ef000e03be0cf9410815b016c56c8acf05022b3202dc00527ee02b402d8b09163e2b040778cce85fb4d3c13642eb84da17c49a782eb01be06fc2df8d410e8a46d416e84e085d709b49a784b50ba600a4836851d0bf220944139019203e35541754007918a001c55d426da0da0bf4014833b0ba61d5c13642fd857a41b419d85d3068610941dc802905fa4ce41a9831b245a325a1a9c5d30d2a2bb21a1c0290d2a2b22177c2ef16250cf685b8ac8867700a400280ad11322bd219ac31b088a0cce67c835081db1b3407642c58dba0402151c2c505450c860e884b08627185430886f285fb174c34a8af885f342dc5cb42ef960a4ce458b42eb959e351458242e98fae12a2136c69515dd084e04b8212818709b452540ad80522b5202dc0291625001e1fc84190bae333c28e8825104e20c49f5874720321e343f08305201635149f2843d00b6066c1d480ad0186001a166c52905990b6635692228393250c6a241af863610440b992b9035e0722166c19f0a890b1617781d503a639da15dc9ab238e0dba153c42714390a8e6f38e2703a2376a14dd0b720c229b2147c26d16910a368ea88f2851342dc57742818db20b1213fc5691e8109f636c87a284f30fe430f42738e1214f495c426b883210e2132c2cd05d5097e94686c902c60cea12ec42f0dd60ed412cc1a52749090e39482b080c70c3c031423784b208dc13f82951c1908de7d0827d1c8108be117823705120a2c72042379c460a347e5422f9eee3dec14a8e0080c708dc031822f04863c8212ccfcb1c460a047c7423784861c547ac422f846e08bc5fe424f80ee070a121c30d0c2508de1d183a5189505260a490e484670c14607423181fe03a417641c9839207c20b5c32102d614e2117c3a117d508ae34b91c7027507de5f5831717e506f62ee93a083530e6c1154167837a10f2086c30d01eb0a843b64063802207dc08681670e4e215c43280f5178648d40318c7d196e317a07ac1f7021a00440b3872710ae2194911869901fe03d4493842b18be32dc68040f581ea07da0b3c401080e10146258b71193230b2086c1f70e561d14008810d0836059c18681a307f6355443187e117220c141a092871b062eb4992822083470c3408cc2a10231059e20d861307f6355442f88630f761f840b3928720da0e447dc8ba1172208841a08bad04222ccc0638e69056604cca10416785fe4f02086c1f701ea355443187e110ae059c83e89ef17e503d639584be800f1f44003409b8fd6347c1ef81a30352043404d80f48457106c4af4229862e0e4c24341f783ee44ac64041f7802207dc94882a1061a08a45e9811980c60462114c3fb0e4e218c3f089ef181d08865c88399177107de3098d750f8e08845d08d5510c61f845c88d7f20e62ee41cc81f68443106427183fb1aaa218c3f08d7f1846060c5ef421381260072108c31b1025081e3cb8d44840b0a8c07a4201985a031c5b841e1846208cc1e841db89fe45420ccd345216d06360e28ec882c305841cc908282c32b7c1cf8afa827f4ee49ea407d80fa3512098c3d7054e370a08fc4111a9605b409882108213038c68840fd861a4122070c52f01fa04fa06acabd1622058c57e40118022042406a861315ee42dc42f87bb01c23c4c1878a47020a0304580819115cd038617d8ae681ab04240088161031a291c0708b21061604145808d7b10ba1efc42b8865081650545858cb7163a076c06a80cd023e2b5c212819883b70c5c200840b041644040aa8b1b0d924a0419c8391047a34bc50e419985424ec20c6c161066a00420b0c01102122b0c9dd8a4701c22c849c5816081c3004439f80e082c31fa456b40e1a39604240308a47002204740848061148e00443608ad7158603849c58b2081c30424070801082130b6400840918c261d0c7ac4065838a27ea008c091021200440b088630fc235fc1fd8b0b21e64d9a008c09111a20244084801107f61c9c43187e100ca490456683cd26cd019643187e10a16215c80c806515da351439e92d915e9019640683fb10c61f849ea88610eba215c80c818d040a055421983910bc21cf496c80650e6e1a7c06d91df0332211c1c98597160d066657d8d4515fd063655d8d450e7a4b645604011833223441fd872710c61f840ed818d002228ec2218aec831b35dc1ed401187f61c9c430875d002206348f78417147e4be455d418d861206320edca3708862b320ccc3fb0e4e106481d819911a228fa0ccc8572032351402781778e7a4b62084c091025a2c52048c09102122c8458b817708322b64920801104b905de81d94091492203457c4109812205dc0ed8b15021206648368ace83332c142c6819882130784567842d021241020f0ca41085607845778301216e20d442b829906264ec20f0ca4115c20c1c0fc81e1108a100406f8afc83c32b8433b859f161d076e1008177812205dc58a880d15de42dc42b901910ca076c5828cb70b1a) (ReplayFast.packedGroup 6 0x44ac29480ed0bf22094413806f10ca407c5d3872127f60eb4361833480b303340bd825f05fa05ec99c84210ba6008c89585f100b214a485188230e96429c36a80e30d321d140378c3f024e0eec3618cf70e324b7c0e085a5213501660bd82fd0842174c01182a1021601642f8842b0a5217e43a590a7104a038c34c93a304ce09a42d281b68363271417e417b86920bf42e98023082644ac07685290bf201bc4128827189a406480f81731a8a1c840bd8c6081db083c01140df800e0b3c57e40cd8116033407680cd01be226451d40df819a037c076d06d146d037e06680df06160a84212912b149217549d8882505dd037e066912b1492290420d829b14720e7c69540cd83f2008c17e802f0ba6083c06680ed0eae2a2453180df26722a4a076c023041e0bf42e9912b0eae2a9a066c2f7004600bc17e82ab0836032407680cd14c20aac1fa8d5e819b008c209820d019a0b040d886d50fa503b617e828105fa032420d83f501da486c54b82f5076a059c1cf8a7485570bf42ce82aa85ef0ca417e85d305ed0bf601180cf0969039e25a85d31496299453680ed08c2209c52f8cb7081e039c53042f995a603b456542f7a25601bc54842ef827a17e2175cb29082e187a043c5d301da021c57941df811600140ef8068855703b45504005800a016401140f381ee03cc1554165804600b45758a3d02ca2b2a14dc2eb147908362e790f481df1a5c917820c81ab03541f480dd82b6057c5b6408b819e00a4002829b0bae022c00382f68117033c00380ef05de0a6c2eb80290116333c9fc88250782406410d8d45031e037457d40ef8536175c06780050052001c07782f780de2bfa077c0cf000e00a4177829b0bae0c3c212808b160603bc6678afb104a0ecc9c642ef8052033c177829b0bae001c26a42ef93c20a6a045c08b0537033c0038005005241b414d42cf81da2c4214dcad503be2b2a067c45f019d0a361828b8c850b16741bf4205862241a41ef876c819f008c067840b059d033e067810d0045033e0119291004608141428b2b0bae2dcc667882510ca41f4067859316dd0a160d18022840b2784102425f87f6175c1468284840b008c0d1802307f64fe42ea9291166906f61ff825e827b147400840dd8e7e0372087cc990279040e20692ba8197175c0de40af861a043a02fc30d020501560658204805307340144025804a116a011c59d00460a6c8368b9d0bae00b40378c1480470a6c05785d700be01bc011891b0bae00b460d82f714fa14a42fc90a3104a20ac3fd8bd505de4064668847d0ad2015460b42ef85de1694609405f853602bc17c8847053602bc17c85d700be148c2d28b4c85b30b6495d42f98bae00b40b48b4685df14a417740af853641b417c8a5d0a52008c057802d172a246c5d185d500bd0be605782f78046103416740af853641b40168b95164a058c4c680ae85df020c33b84aa85b30f5c16c429b8b260a6a16cc0ff249d0a6e14d802320da246c9fb8694859f0ef495d429b805a41b414d88990d2a174c59891e917910a6e44c829b1755098e1879130836f14cc4574023804606dc8368b990bae00b413141b7804641b40db851d25a6131c2eb80c114c506de011906d0c2614747a28405216e50d443088050a5a06da011c3fb1abe008c83682cf0eae17542e9826d17450b3e01182cf0c2614742bd42cfa0da00b45ca8b9b0b3a145c5ce88ed0bf5008e2c98022856f0e7c5c6402389c641b4016829b175642dc43187e100462e3a140c0ed14c906de0db8bbc846b4a743cc416b834a05aa0c2c393030906c61da930b0856096400e41af8a520f920d5d02f03560ed40d785b102e20dcc10641afa05e06ac19640ed91da29b2067cb73196e2d82064ccb7201e0da201ac333266900ce03c8512805b001c2ce906d006a001c0198593005a032495c80b90a3a131a064c9c5173d00b6003802d0b264144836803517320a6c5e0402d805a41b401a8007006602b406481b100d229b44138831203e1f84a05841705f103260038a5d172e14a420b8309216a02be2c98b9e805b41b401a8007006608445cc8a63010e0c042e98631005900d64f08034815b05cc20881f9063610ac1628d28806b17c4003906d00660eec0b98411015e414495c8593035e03240678d51063a269404981f1031e02b42d280350a322fda057c007006602bc48d859300d203b42eb85f7104a209c80c901f1a8a1332076c4330e360eec0b9841103f20c6c0bc8d290c9a03b2057c1b100d20a6c019806920da001c1088c2f08421f4c99c82b70daa02bc60e4211877605cca1c8d7900360844051cd8f007a169405141b18b26001a09ec3ad035d02be0c7813c806700cc0d8828120da001c52e905117322c941678ba30baa106c11a921b08c202ba167d06d059e174c96a8b9e859f41b40b48b24851b0b6490d42818bae06c401980070bc6293c8288757169506c6019906d000e22649f08a4b20a22cac0d88b3527b20bdc59141b1800e41445959409082e35fc5944033836200cc2eb85f7104a4064003810b05020a345aa84210fa6334436a818f027a2d240cf828f8b2601a2146c5d70bee209480c810b25aa01a46a28d7f051d0a062f18032839715748da41b182ca00ce085803281871bbc0d84033a0da00cc0618b248067359c003906d173a14a42fd88271056))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c051841908362e443be823281470e44695408b800a0bfc5ef82f501161694051408b800a0c2453c82ff17be022c5738d85000a51e49ea8bf3172203ec06c408b800a29e45ef810d03462d0c09f8b9080b7001417f8bdf05420bd436a87030146022c11986eb01b610cc02d40a3800a10dc57390f3074206fc5f5408b800a04340d18b4317225074661408780da123a038c5cd1a95008e0f9802280df001403885a3010e01bc5ae8c53175a310480e817480df021c2d1807100de028c948808a814700141fd8b7f16662d9c2ed818481170014839944907262ee42718c22810f35fc03740718f8e01be00285a320da01c462b8bad09c601bc60c907d17d61f5c4f74071800a168c8368063010e01c4045901d027d022e0028bcf17a603245dc4087800a21b41fd8745076a021c5c18b3301fe059c9e4839f0fae0364a058b52810f00141da886d07f621c4a0480ff0856021c0458c3d01b208cc991408b800a059c1cf80d917bd021e0028bcf17a62e842ec872f0d32249a038c00516fe2e0c599822916cd01be0028c53175a4ce4620402382c614d4946885710c21ecc3ae80231ae100be002827a805b00146258c79254a317a014c01b051d00860028029151d006e010801b084a40cc16383b7258a16c40168273204500b6010801b058e084200dd06d005a008495c801b1af20eec0568173014500b600280211f4e04140028021005e0eec0568fa7154a29a454d83fb033e01bc55a802d0d8633dc53c8315073243da037c00500423e9c55280ad15360fec20881f904320c5453c8399011500862d18005004241b40378c4100e2312c107891b1832066462b4071800a2a3c184807080df00140108a8f08560ed40378a1d041e0bd45f58c19080a1c9c42f87bb0c264c9c03dc84505163c82038c005082e2eb46a290190fae4232037c005004201c45474021804201bc2128cd900f60ef448d8a1d05ea021c04f82f5017608fc88540bb800a2fcc0cc8c0e813f00142008c23186a30f4364802c80f7083c037402180de103466c8a231b52490c17a8087123606ac03d8021047e02563098ef2804300142008da905ea33645c88c07181e25dc2ed928d0842215c42f9223203221943dd869d0d361cb436b8021033a039446c407b800a10046d482f50762288c2128cd913322e8461e8bdf186a07d42ed84210a6a4a3442b885f10ca1ecc3ba880325821cb4340869d0daa1b5c12c86130a42211426e86730cee19d41178c3105be01ec04a829f0d420f4405c831909e2048407281c6810f00142068aad14f22a1411f83fd0d924a34121885d10be0f3c3df87bb06724aa4159406f810e01bc04f906d000a43b204fc08700de001454d8393062e1004045c005082e3554943885705ea0bfc80c88650f8a2a1465b82a1005e2ad45348433033e36d49c98366810f00140378071000a06ac5348d550832218c3f0834114f101be002806f185a2a94170800501821eec06b8bfc80e335fc13d406f800a00bc5e18aa5080209ec6bf800518be081c393406b800a0412016d3450e4900a69468aac80471b2427280708043100405d853509de4c9c1e78241033605640a3400783ae00168368023004200b40038005019e01ac03780290b3a06bc073402980d600840168007058e033c014802305fa298c0438bb080df01ac010802d000e0b1c00280cf00520bf42e98b2b14960fec175406b804200b400382c7000a033c014802305fa4ce412f80cd013e2d82014c021005a0a8400382c7081e44ac2f887451a82350c2224023804600840168007058e17c406782fd0ba644ac3a28d411a860b940148a6b178a111c13c4029804200b400382c70be2033c89587451a82350c172802305fa00a403581c9153900a6010800705fa033c01682c722562a9c1668c608047008400380cf005a0b1c002912b14b62cd45b983fb168a0c0c67f40218116008c037809f0042077c014829a80df00840ef800501d9008e0ef800522562a445af8d6700de306a010c2fd0ba605a40ef80210046102c18580df24f6001452882d1164d037e17e85d303be00148958a9105722d7a010c1df01be04f4010812701f904f6002912b03be2a445af8c4d00d641b45d740df81be0084203944b05f900860ef800514a200845ab40df85fa174c0ef800522562a4406f8b5e824f00a40d78afc81fb077c14d8a89031641b452f40ed80522ae206fcc4d00d609e45d7841722fa310a066ca932672298a043c41f0db214a43d1406f831212d2002c0290009016620980fc80774ce40344005819a042c00280df024d0016002806f00b2001c066810b096a14a406f8afb083e09f2002c06f0baa016409e85f9104e407c6aa805900de175409e85f9104e407c0768289076603b4043805900de1754066813d0bf2209c80f800520da0cf2002c5d5021604f42fc882510ca00142f884210e964b0401d80e30d32099c134859b036d03b602c813d00de001c06f8afd06160ecc41182a71595037e8c6806e810f016403785d5019a042c09e85f9104e407c0028069010e355406f408780b201bc2ea80cd021604f42fc8825000a01a421583b301da021c093d06d02c903b6037805905420c2c15393b1000e0be2037d12b00b201bc8368ad880df175c8958059000e11ea02cc0cd00b206c4011802f05fa174c150841303f2) (ReplayFast.packedGroup 6 0xde409784a1092638d2097ce2d09363f5208cc5b323250106206804081eb00cc18282fb0339025610780db05a209e447f81aa8127102422740918e0e4f9a044c405082e0bfc1b2407ba8120322011c1f300450086010906d164901563a1891c8043008455b85a302c900860b2802101222d2a010c16500422d4403d8b550e7a01540498b4e80f7022403d8b46804300843128b5501122d1a049c58502c901ee0b2862516a216145198b4e80ab07342a1807b16aa0154044c5dd07f609845a4842b075e0c6c59b922d05d101ee0b2802102ee2d4202acb47030e4ea2010c1650bc21cf49588b4927ea0e6c80c87d727a9004e185830f00260084044802b05a200a4185802b27760592015c05500560c2c17a84050c2601ec04a4089861e00ac02a81cd00c21c4425e911105ba0b6c05384d104a90086009806100aa0c3c185817b080a02240c58d6701fa008403581850e7e043421080930d861b244a481052202173c8c8817f01ea06249ac883281eb42a41bd409388421c8c42b885d10be40644058803106606242b8858901da0414293931c8113004c185817b061e164c0c4801b02710086836817280270c3c0158093061606bc202813501f6022402a811901ea039c0108013004f41b411440218042415c66c81208027024c097830f0056015407d8089061606bc20281350232083417a81f5047e1cfc06f842106560a642ee80f501ce109442b885f10c2406443287bb0eba330c96081910daa1a6405c825926161a8400e814505b63344009812102e250e2009c027059e39ac00981571971051617992d1071504d607d82cd072a0e7410680e7057a037c393885710ca32dc2c9804e825f015421292b7000d0466212840906360b141a8409380aa0c2c83d4055889a0ee4003402b861e0c2c17a802b089a11240308425077206bc20280fb011233e411e825104a6490c106800d0c2a04841d983bd064e0b3407383f108a20152015c12f00c20c2c08c92b3089648bc17a91c7012604d49598d31238e48bc9158cf902f60b4411b81f1265a0b540154135a486471c91592b3026a08dc09ccd6701f904d69598d312486471c9178cf9265a0b540158d6703e206da097c119061e083407d830b241e471c917922b256633e411b932d05aa04bc7e78ead0662401a097cd3105ea112c049802b03e2039a08cc23d061e0c2c21282f5023201ac0d784051a6204bc090872710be1eec15982b101720a641a59438825f0c3c035830b035e08f417a933a82330c2c30941179ed2475411b40f5841a0e8c07d40eb8b4237740ea8e72819733a464881cf19f902ae055802901cd02ae166820d063e0a3c04b80df11fe026e2c48068812f1cfc003409380fa1134789408d81ce0b3410688ff01bd01f67908df903aa3a1a02ac31702b64eb2019c16705fe05ea018c19d28f206aa011c40724ea519c9198857006240640f0821b028a087200bc3190b260c3408c80f5002e01bc117815904d2072494880cb0046167413e40178b4a103c18680f50232005c2c9831906060a8494880ff05961d1409d808f01724c9402a8033246604fa02ac2ed03de1a640b9818902d201f4086403380f208e41f69316805b1c440f7401780aa084c04b809b011a02742c98319002e09740d2816b005a00cc037822f02b209a40e4827d0196008a019c08f264900b6049809d00c604e40979379229a45ec075401780aa025c049809d060600b403181390266103c08b89a5050a0d3c15f8016805b023402a8213012602742c98319054203fc37183dd07a600cc0f3937902a601bc17c8155015600b2019c0ff054216e42e0853f00661844240848f026a4532019c0ff046203a4019431988164aec181c59307220c0c08c83bb077a0ed407a806f252208bc14f8269039221cc0724315894e1ab43578ffe862349d412143038776018a0dec3950379076e2e581da800b00149d541f7800a07da119c0050465018e0028062844300141104011800a0042100c005040107ae00281ea85fb00148134061800a018217cc00520390bde002886c85df001466342eb800a4c32172c00521e50b86002907285bf001456b42d1800a2bda167c00511450b360028a9a858f001455242c1800a321a15cc00516cd0aae0028c40854f0014631429f800a317a14dc00518d90a3e0028aac851700145e54289800a2c6a140c00518cd09f60028c7884f700146454279800a30e2139c005190509a60028c7c84bf00145e34243800a2cca120c005175908be0028bc2845300145344219800a2c52108c00518e5083e0028c18841b00145474207800a2c020efc00518a1075e0028c528393001462541c7800a315a0e0c005161506de0028ac28363001458c41af800a2a120d5c0051845068e0028ba0833b0014616419b800a30d20c5c00515cd06260028c0a830b00145f5417b800a2f7a0b9c005172105a60028bf282cf00145fe4165800a2d4a0acc00516e1051e0028b82827f00145bc413d800a2d72093c00516f904860028a58821b00146074105800a301a07ec005168503ee0028a7881db001460240e7800a291a072c0051901037e0028ab481b7001461e40d9800a3212067c005155503360028c4e8193001461840bb8542120c82440ad94de0e7454940a3a3ee14ea045c4332429016e002867d0cf60c2453c805b0116)) (q (ReplayFast.packedGroup 6 0x28c00781208157048407c80a3835e01ec163906d09c608a203dc1210156103412e4065819201ec0328c710b1a0842032c07b0192033463a821111a2032403d80cd18ea030403280b320da2ef40518d45153e1e643c68cef2522309a066c07b018203240668a9f27760192066c07b019203348368bbc819b085408580c100ca032403d8bbd0842008a064c0c90e8603240f880d9019e030403280cd197614ec55440d98b2e0322067c0c113a60192066c0ed0021032606680c920da097c06780b3083a0304032873f00460362066d06d04be033c059841d01da06c40c980c100ca041c06c85dd0026137c21294610199041e836825f019e02cc20e80ed03620304032842905e209cca0680cd00265182067c0c9020e033a064c0ed03620304032810b00c207ac0ad8cb91ace1e2c064873f2032036413080b3261241b412f40ed8b4603b4009926e81db04943a180c100ca334c07680b3024609cc82b885710ca32dc39f80d8824b1cfc3a180c100ca048c82b88572466097c20380ed016603641de814f1946004c1568f088247081406440ed8e86081406483b10182019482b885f0f76004c0838f110242033405e80d701d90306060807b0422048c19481eb05920c3c06486130c3203b2091c0c100f60844836825f019a048c06780610e7e03642008d7b10ae217c00987bb084a4ec414c82a109de0322091c0cd00c601ec108840d282a02cc200906d04be0474212873f1af64df406c40c1824a1d0c092807b20da2ef40608a9f101a309c30984050a5e048c7a28f530d521c447a5412380f61a64353922318e903060fc812500f641b45de810b00520044060879300f614840b886051b423d12060c07b0a42042c0478c270182101485b83012042215c42f88350d3240643ba88030796177c4198123269601a407184d90a2615d42874125a4da01ec092813103da31d4836842b177a02cc99c813483db1094098d26d0b9a07e411a840d249a4a9c0f692511b8604c43098d33067e165c005423580f649b454f8f590c261e4c1618f1702e30c1c5fb41258bc210cc353873880f701ec2d1807b20da1634092407b80f6106c20c80d912fa097a03dc07b2076033a03dd06d04be10640b8801700f505c60d883fb20da097c0b88273046a24da0b8c26d01b21bc40d88171016509b620d83fb25b606c411ac3a501d9028e0518bbc83b7168419080ea815b02b45384163873a30fa0aec15d074a0e8c0e4415d82ce0e840c24005800a06dc103816305110016002815d027904fe3448456826b16340344065826a2dac09f8065165a0a1c09f8065165a08d45bb81db16f60a9c55f9261016632dc434901f251a09b2153c13f046a2ddc653826d8b2e2dd20edc13516d604fc0328b2d19b608d45bb845904da2afc65381db16e9019611a8b77026a2dac09f82a701664ce46a28b7b0f32407c03292cd1af62d62032c13516d604fc10a823516ee0a9c059933916f61d0403242a7826a2dac09f874307660a9c55f813516d6044c7938b5907462cfa153c13f11a22dec09a8b6b0766108c96383d5081648b49b98020850f01545ac426d8b4604fa09ac235027e41b409a42358b1a04fa09ac5a3024b04945688d8509522e2a092c0111b021e643ec93f513de300a059c0b318b241b409a8bb281670a9c3a182a703e202cc0928c59069a0a9a059c12518b20a9c1368b63041231948368bb3081a17349148a95183e101418084250bbe08d451780e31b8604c493480b30d321fb211ac235183d09b6153812518b21d0c1369251183d09b66b38a94824b0fec54a82a704da178439e8309024909b6136903a826b04d45f8426d882e106c63240ab81560482102c01304da005c10282bf050e048421282b0857f0c2c44b42b185424eec121813d028e4ec4149c8571af50a1e1368017050b01ac09042058e7e0812136c017005108161368205005109b603080170241098e0148121a0da0482130c40b04bb004ca0a4259882a105c20f82c70026037c39f9460824308a412c80df0842008c090425984524aac12c8d7f059909661638d810f323514136425580263c42129c243026a0562128c15927c2067211cc3fb080a067211bc05d205247b210bd06d048107d620e81f507a20a6410b422b882207e4237421d91fe0a7a10dc30702cd084e3a181f1884a0c3c22a83d703e107ce2cb847483e3077c212830f01fe14bc990826283bf0c3c083874326b9041e1878129020e07cc0ef86d503e203f408684070fd21c9c4b2817283e30c3ca3581f10766077c38186fd1f523f3414982871c4e471c7bc41f38dd6077a0f8c30f072202a437e81de83df3c1c1378ef883bf0ecc18782d9061e077c05441e1840e0b5c16841df8e864aec1f9869903be1fa40b986a7244604320efc30f2576102c309946b08560f541c382e704563bcc78982831e4106d60bd93e101f906960bd818b01fa4c6c0c240dd821600a206ac0d501ba2d5a0c8c5cb0a6d05fe1cd83a1055505de0e4827d063e0a7a0aec15d03bd05c66c29478818b081c1cf818a8063355443187e128f200c406282b882d706d493a40238bba008a0b2c15d28cd04d61fd8134829315640a4415782c21a4c57e415388c64492097c12f06f2244468e41459d7a05146fc40cb88e2032a0a2c1cf1d0d04e675d81cf1d0904d694289ee825f) (ReplayFast.packedGroup 6 0x58671f81231fd5057e774922b238e483c7b68e17052a3eca0acc3d3227104b6027829f072e0722095c0e702562fbc1cb8be482571a4c0b1410f89f6451c27c82ec8147040410280a282030c2410d401b803601a206bcf43029e3caa061c0c31be237dc0908df2817b0e3405e40c783ee043487b81688187030c79681231e71030e098814f1e5102f603c838a8173164c1714085880a08fc1d1815f0d921f0c0524083810602040c540638036163c034401f80c62efc5c6803514ca021406e8ad307f64a1400f4085965e00d49dd8a6480c70a2c3a18b8d00c62ed41d98041165e02144718b9c810b49d442f87bb006a299405e80d702262ea2031c063179a0a2c1048b2f080e116434c8b8d006a2994183926880c70a2c3a1806308120ee49e2406397520a2c2c68bc90b4623fc56940358516018c0428b9d05fe02e45e6841b00a600d415b8ba8817304b4145406384262efa01acb8d006a030c5df8063010a2e7417d828b216e13a405c80c720622cba061c2bd006b0a2c01a8bbf061e499a01ac03517990216145929104262f3401a8bbe80c70a2c1cc88d1176900d6146921a8067145429881608063018c0198031075a043c042831b061a0bd43378179018635540da85a510be0194247875b0d6e1acc28a86991b7d00c60188085061a00443098d5520da34c442f88610f761d743f1806300660ebc042810107ee10dc18d82f50856033c20886dd00690406042830d05ea41b468681a2810b0c34042830f0339021603180330202043c18684050e4e21843ae885f0f76184c17a80130402056410182b302aa08f4154808482030c3401884050e4e21843ae885f0f76184c698806300660c6c17a8013025610ac20886dd075e00d608080348067004c0198175030741b41174175806605d4836822082ff06ac1cc817a82eb0bd483682e100a505c633493f0806700cc00982f502ea059c202872710be1d6c0b882e50b4a05de05a816082e300c4009830d0c2605d401984050e4e217c3ad8857101e21940b3829f042a0bd40b88011032605dc032817f25aa08ec072417f838a3b4438a8ee482ef1adc3598515016a1a6407f84cb0a1a09a423e85350bb615b20bac4e3006505c618686130062150c03183bb0b4a4f740128fbe80670854009830d033a06ac019817a82c3019435b412b82b21bdc10c40f1833a06ac13c81a302ea0082018c013006102c62038405004100c6018830d05ea16242c992d504fa066c082827b051208e420d83a5254100c600980b120da0c3411c80310b3a09f4140810500670e640194031802602c483682f505ca0584031830d19c200c2058c1df00c60c6c1d7906d061a0bd4078842b0256067413e8269045e056482b859d10ae086491680b103960392095c1710b3a033c095841902e6068c16f83a50df105c60cd84e3051504ae1fd843f0fb61e243ee87b10fb21e3436883af197205541aa823d0b3600440da807b074a0a5c8e481dc81e3018c18682f519c2043c078827d020a0a2411c83a502550586144812b84fa0a2c13582c081e310b40dd811f0b62089481181b3025603c2018c011006209420adc4af016d055e96a802e80cb19dc032414f89460192041c08300c905262938064827f12840324135893e0192098c49d00c904be24d8064824b12640324123892e0192090c49500c904562498064820f1294032408d8636023207dc137225101be21b806e81e7173c079405d80ba47b207cc1e302910166069805881db0e941d0839b17c5039e0b0815715c100fe2e68f6f007e210a06fc24105be326c12140d983920a7c13e8c9302b100ce11c82e11aaa218c3f080330875013e0bf804e81ab05dc10c4033860a00ca067c25301f903360b3817309c605ea064c061001d0316035800e8183165c30085fd23e902fe836858d00820712040c08100c902de18a8fb1094e1aa47da40b58a320192059c745252203d2058c7450aca0654336906d016225d40e2835907021b9418d86ed0e8a35046a1837d097d02c637e8ec28157005c00740a386020c1c0bd409b839a0352046c3af280102161d7810106a901ee042806480a305740628218809f07041c9820680530724134821d01c9009e26b812f00c900962358064801f009c090800f082207e41d78263004a384412b91b5045601d40149105022a17bc05a80b1016d00a60078121004e20b4147826301ce0ebc03d80250456013c37581f908223844163831b2516193436186cd027e433c39d8857005208a2012c00f0242009c18d841103f2009421582c4804b037c03d82c70836003c01383af02424d440078027075e0484208831b06a233e4416828f00a2009421589b1009e34b40dc82670a6a063c1148227053901ee013800f075601ea014c1950bb6203c97d903c804f003c0148027057a0b1a013c08d009e009c6c08810811b02342c980e6811b41b41668029034e0b1c1cd83fb0119009e166800f04b2048400d80e7004e1b5404d80bf058d026e3638028804f0b34090801b01ce065c04d828f207a176c013409b824233840074029801e00a41dc807b84aa003a014c0df058e0fec166841f0e4e218c3f0818301f5003e106807b02420b1c01480e7001e0cdc147400f80f60b1c10681210052039c1d083f5001e02361148d852601003e05581210052003c046809a801f))) (q (q (ReplayFast.packedGroup 6 0x5cc0b38419261e016c8f74039807200c6009800f003200c495d40398026026c007402d8026003c00c80390059012e8368241066e007a024c7450466020a01bc013001e00643a280f50826034c02580bb1fa1008e01184be805303d40414023806e018c3a2802304320c140414023802600dc3a2806305ca41b40078019004607e40248fa9060a017c057829f045e00a412581931da607140f2823101d2451c47d84cb210e045a024c013001e00641df80ff00be02bc02c834722ae03dc961810f1b79008e03182e50092008c015403780c6062c836817302d2059c01b810c8107004c00780191e2d01fe8368013001e006417e818c8053018c06a8589005101ae42780091ee9018e009800f002e006408a4049a0da0442011d06d002651240728023045d00ce00980aa805f00640218048803741b417b40138026004400d82050146018c9ab401b82ae042c00980110036025a009c013042a00ba009c013030601ac6c483a1042d00be009810b006600bc009c09700d6042c064801300d20734836804f00fe0bf40e28eb3060e0c0439f8095018e0e44829407f809e04a2009c157012e042c0648013084a1882027c07f0026018c085804f04e901fe2cf801280c7168c009404f809e042c031801b0022020403f80690b3603140c28ca70209018e2c8804f0b26020a027c10b0166018c0084033801e025c0078101001e01ac06e801125aa01a4027803301420902027c00f00d6037400892d500d235fc1178195009e071407741278a6a0c9208ac74501ea4e0203ec11500f901260248142823f07d43c541179f9a3f040908fc48097034c209805f015e012c105411185d60bdc11741099afe1d12077c3bf1d6903b603c8126807703b4007924d030241b420480ef0b1a1d0c92f8a9700762992077c0ef0b3e003a077c00f0abe00943a18f3481db003c7d38011249a0604914820920da29ac557858d24ce02fc2cf80690abe00940ca91a11db102b653780ac8167167c04040b181da04aa052c0db021a08fc0e3409b80323c4c0598f5880fb05847ee403181fe0562010c605019d0066018859f004201f41878019061a30ac20282f50e4e217c3ad817717f50066836802100fa00c417a809b11a200648f7409b80fa41b401081110359022e6ea81251ba102267418e85020e3722042c089010a04fc09a8e2081133eec70f814f1f8d021670d81071f7901f62c6803080e33d0c09c812f0afa3ce2029cedb027e3b5a01ac0251e55008602980310b3e165c18680210c26058c01a81950aca41b403881cd1d7a118c4ba90bd00f901c60b181cd20da00c4038855f02da3af4127815e80a700c42cf830d0c26058c01a81950aca073483681531d79008617a8163006a00cc0ba802080674fd41fd90190fae4e42010c021061a0c3c01a80532226311c5f2853502c60c3c01885cd032a176c17a872710ae217c80c880f0eb615b4019847d0f063134911810911b1014e01880210b9a0c34077830f02c6014c6148bf9011208fc18686131eee1c547be4053994e058a010c2f5061a0c3c0b18035016205d4045805300422d5c59e808516d9014e1878163013606542ed8031281e32e4210841d0f1e014c40580a518f6234462d408ba7ea09ac3cc83a507421e3459c8cbb17d1022662383a317f1014e0b1830f061a00c45ab8c11189a100c4688175187e311c85c86df0ded00d6045816320da0bd408b80350836014c1d283a1170d00d6045811702c641b41868089172a329c0ba80348113058c836803102ea00d46538089175e23445d24117806241b40c785970069022e0b2906d061e0c34018808b17322cac2e6811f00e205f48188613026e04cc3c18bc503322ec41d78267022e2e22045c16520da00c404588d102aa2cd420d81ac82ab41b40188ce100e200d40aa85351aaa2174405854b0b3e0092045d06d02c6022c01882f50336173481881370f06111c8f7419b87f615940e681c516520e6c0cb81a91da61cf459a408b875e0e44836803105ea1c54382808b088e014a0b2c16320da00c42cb81650069063e0b1906d061e329c5d341758b2e00c208ac175022a04bc71841759c7204fc7eb41638062168c008413d827a3f220afcdf91e5e048c79d41479bfe3cd40918f40827b388c09f8fbe81af035c6fa4005827a02d44c080051be904f603d8466800b07340028605027a26046ff413d839a0014040852f068904b679a8f49022a3d02093d4770b02160a067c163019e3cb408a8f38819f04d40928f28812f4eec015d06d0056033a030c013097100ae030800f20da090c212809701620084018802b05724aac0934097a69e025c01582b900c2003c8368243083a08140db8175084a04f41cb831700624c243cd87c906ce096c80b406180d61094009906d00c2102c93182b080c30084035813d07fa41b41218013084a00ac15c80610e7e049e0a3936f26e503f635d8718805700ac00981df050a003c09e83b301fa0c1c1d18f08805700ac0db4097812e051a015c205004203f40ef800f0056081401080fd03be0bec1d88285027a08fc0af86c90b3a049a027c04f025a08620bcd06d02ea05e40c78165003d063e83681cd0b120bf20bcd06d02ea042c0c9817905d6008c14d4179839a41b496a82fc82eb0ae40c982428297188c0a582a482c73cdc79581211e85) (ReplayFast.packedGroup 6 0x213a03dc07b017238ba063cd0700b613cc2a940c180b613cc2aa40b9817219cc03c8e0d195e34c484391f105c6380402b8dd700b2155c2a8805b0a0a391c2e48dc7049214043d082371c8901ee69881071e5e017c03d80b900f2421c8f882e300b2155c2a880c501823a9a062c05b09e60292060c1071f363bbc7fd82490f4240a430640b980be15f48f8814480bf004402f80b8817f00e4031911f09e60294008805f0aed022e0458dd28177006489740b7805a029a012c025024d02ce09881251ba502c67f781071c7102ae0559002815f01640318551014902ae80286ab1f71028e0518fef1fae053c71c40a3814604840988e30814b00c42e440a39c86048c7f040a18196004204fcf1d1e3e04d478c409d9bc6377c09a8de4807f0d8c43e800d007d00be0a884fb09ee216a003c007005e01ce01980a6805f02d402480130e22212c06b4007805a006425780070056123c03680730281001e0178711000d00be0179174804300648c2822d0281001e0108006813702fc003403f807e001a04cc0c1000d025e0708006812b0644003409383e6001a02ac055000d0106020800681230464003408f85a6001a041c209000d01fe2ba800680df48a400340659ede001a031c5fd000d01862c2800680bf1664003405b8bbe001a02cc5cb000d01463a180068097181c00340498c0a001a023c603000d00e63008006806f173400340338b46001a018c0070b3e023a016c52f000d00ae2c680068053445400340238976001a00dc0b101cd005e3c980068027165c003400f8b3e001e009800f000e00a400d840b084a077c00b81f901a600c4a1c4017805600a400b906d0046090497f83108047006c009800f03be10940168029000e005c00c938b038e00dc14d401b805a008c014800720da004c007801b045e03940e4907d0525006e016801b004600a40038017039a41b4009800f0066012c07980de806700b41fd80170092008c01480070026003c83e815d013100c60a5816e805b016c003402980c2018c003c0290026003c00c8613005a02dc352912b097e109400380ff00621c54009800f257612fa018c013001e077c00c8159263e0502016d12b097e004c007801901fe1454296802d020600c401583d7249e1a640b58065036900b689584bf084a1c54003c013001e0064a308006802f0044009800f002e004c309800f00323c4c07a802d00220ef403f403180264aec007402d805a017c008402d806600440158013001e0064028802d049a08148288039006200a4009800f003205a40d582ab05764cb415a40318b3a00c402340398052004c00780190072062499682ba806319740184047814a04340e381bd04f500c604f820e805b014483682ef0056008c02380630b3a0334018827d045e0a7c134819d0a6a10740cf85db20ae215c01690190f66451c10f84d901c61a9c31d40478026003c03782f9008d0146009800f07220ef41dd806f008f167406c402d8052004c0078019005900ce2c98010805b26ac1b7809d243e01947d08fb104ee3f2a014c013001e00a40ef8029005a004c00780191e1e10940238a2700a2024c01940518026003c00c863d0d0e1a3a019c02d0cce15fc004804723aa01d40198013001e00640d281e10e2205e47614047805a3c3c0148013001e0064205934f215a46b40234029806600a402887171e4e00cc01480510e0619b43a240298066018c07a80290e8a4b540848058805300a4031c013001e00640df8082806700cc02fc013001e077c00c80171afe0452019c7110026003c019801924dd00ce019802d1242199c78791470afe03d403a81cd0026003c00c8141027613143098fab1f5a38547638fb907c61bec7ab4031a0da00c40bf84e3044100c683682e100563334078402d806200b402f86430026003c00c83b90e2202a2018c031005a017c3218013001e00640df806281074a44011405f812202546bf8745010607bc02f409581220984018409180c6024404a8713000d0256018905300c502460318013001e006404983b9012202a2031c0310046016e0099291001d00e6009800f0032062413c82b503ad00c63888013001e006401880970e2e3ea2018c013001e018c00c805b24de025c381809520da00c41e492d503420bf40e2914b1dc900c6015906d0026003c01c82fb01b6068c16881df02f200c202dc097012a00ac031802d2442004c00780190e261cfc04d805b1eed026e009800f003200e41378f8f00b7109431e805a807341b401c4097812a00ac031802d012e1c4404d403982e6043401c81e881370e449108013001e506404d8eef0d5a3df48a58f7e81370a0c0bd82af2465025e309802d2442004c00780191dd20254015806320da3ee47c387070df61cfc1388fb71eae05cc08686390d72197c1af840724461a6c19140958026018c007807f0e26047203fc0130206003a031c02d2442004c007801901ea3ba483680cd00c609c43888f8880c7004c07a800f0032020c3898f0880bf35fc8368013001e0064066810d276e05ca02dd31922960d8413240598e2201fa01bc407072e0c5c08f8cf28063004c00780190bd23562016c013001e006447c86a720da00b40b9801300620e44339800f021a00e49608869203e1c4c19792750056047401b40398026003c00c85e8806300e4016803120da)) (q (ReplayFast.packedGroup 6 0x5c24790f1002a02840024009800e000c019800f002600ac005861300ad0006015800f000600040038015091e13e438a871700f500060158013001e00e40018033000e002c0318001001203142a086230c2a13e438a87170d1a02aa004c1ff03f207f405090f100390006279800d00124e7400080a4801700e401680bb010e0d8c30e800d0c1200162a080c4800700b40038717001e000c02291f10185000e00280070e0a000c0168715005601040344005805a001c38b800f005600cc0098045018600f40168013001e001c38b8045018647fc032871500660ebc00880051d19001e00d800f0066004401d8023000e002c01c80470042009c0369141013e074473f8f51026a3d22005c0310046001c01d80330022002c007802b0026006400f8029009200ba00fc011005a01a40cb819500da02f401f84fb2302007c0688025165100be00c8023000e00ec019801103b6010c014cd1703a6324200cc0190dfa00a200cc0590032003c011801b006600440038027810a074c05a8df48033003c015803b00f2008c1c580590062001c01980110036004c01780350032009a01ac06d22f6056c043402f810e187402d81fb0446347c28282472851009e034819503b2007c0a480348047003c01d8033005e425c0134007807600cc008800f0056004c0039185109e0084018804b03f243c40754021801e00ac01d80790e020e2c4279185006600440058013006e00e487880210b42008c6ab404b800e1c4402d804b009300ec007802b230a00cc00881db09e60132003c03b0066004400d800f000e014c0ed8cfd008700c401c8063009200ac00984f3018a02640a686bd01f9001e0078033016e010c00780071dbe04d47714007801e001c76e81351d75010e00d8eb68077006c007803b008601240a3404d895a0262021c033001e02da01dc01b001e033c388812c80470524056401b801e00ac019801323e2006c011803a808309fc761403b802226040ed402388c611d200dc03b00c6006c0078023085a0894429803109ea0172011c033001e00ec0168063008247c4015802306da076c00840418086019a01dc00f0026023c0078013213a00cc00780130046010c02680888047003c049401b803607f41f083e703f600ac019803b038601d4011838680770f841f3838900471bf46a0401b801e004c2bc80330cb20f641f3834f0016006c68b400b801e00ac009804f05c6008c02890c1008a00ec005800f0082014a011c04f00a24304022803b001600cc0158011001e004c4278055004643c2020c0512182011401d93cb001600cc0158011001e01a402081d90102052471f4041801e00ac02780512182011401d800b00660044009804101da061c02ac0b51aad013e02890c1008a002c007807d00a24304022803b0066004402784c90545013e00780130af2014486080450076002c019802b002201ac026918708f21c64027804101060c4a027c18721ca10248cd4045801e01ca01dc0510066003c01d80a90032029a01dc0330136002c00780130076061c02f400ba0da00ac0058033038a118c02783d307aa026c009803b030e003c05b8011008a0e1c380809300e10116019800f016e01146cd8056808b002c01580330026003c02880b7005e01dc022404f80160144015803308a6497c21381c4808b003c061403b80a200ac019805502260712005c02d0066003c0538051002600cc0078011015200b40ed807f00de013c022803b001603ec02b407f801e01440098033005600440ed874d0062061c204845307c201fc38586cd013213cc051407f80a200cc00881db0026061c204845307ba003c054941721020d7402b407183b6030c017c03108e200ba035c06b00e101de23181c507061fbc38c406b80d6355c0e781d5025e3b32035c07100d6355c0e88de5024a3782013c02b004d01c6045807f1d4604bc7524027812205c4013916f00ee1c5403840778026009c8ff80130066009c03b808d22de0194044c01127ba001404440918066004c0138077011a45bc048871500bf004405a805f1be90246009802705c6024402d8508811b15e407c82450822023203fc08b0166041c75040778056009c0098033007b0db423a402780ee006401e80270afa4fc488f80790c2208c203dc4af015500f603b801903ce448c01e809703ce054c2be80ce80ef42ac05a80d680a70274029814f020e3b52038c077016201c40978e4280ef3fdc7f581311c7d01c609280b080d7387c70e81251c41017e74181d51e39015e02f806100ae04bc7a2405780ae1c44724405780c2015c0358e371c7a0494720406b80d6041c0978fec80d73fcc0988fe680c301247ac405f80ae3cea02ec03900c6172405786d30c2a11ca017c03900ee02fc06281cd005d015e7ac80491bf2015c09f8f4480b31c44014405780f6015c6dc8d990c82046a02bc07b1a6201642798f2f00fe34c4063908709f613e403c82e300d6015c060805c80b3016405c807b1fbe425c76c80330022074c38b813c80b3016c05c807b1a62018402c80950e9a4274038805e80b334c417180590aa21722030d08700f6140c280806100f20b8c03580570aae47c402ecf7b1ce23ffc7d090011d520174815824880c302e403d848b280601848f8805f213a3aa40e78ee0817301ec7178e410c8211cc23b800900c2) (q (ReplayFast.packedGroup 1 0x3d247a88135020e3cd41488dfe8007000400387150e2e003c7a48f51024a3d02000c013006600ac00780070006002c01c8001001201841619231095e) (ReplayFast.packedGroup 0 0x400387150e2e003c01580130006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31121 : (runProg 6 (evenMask 217) (s31121,get4 s31121 0) p31121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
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
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h80 h84 h87 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s31121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R Z7834 u54 54),(R u1 Z3 1)⟩,⟨Z671,Z4551,Z671,Z671⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5375 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u108 Z2472 108),(R Z6801 u54 54),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z159,Z3983,Z159,Z159⟩,⟨Z999,Z4802,Z999,Z999⟩,⟨(R Z1788 u39 39),Z5746,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2693 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4143,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u56 Z1217 56),Z4986,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2015 103),Z6238,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z7417 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z504,(R Z4312 u84 84),Z504,Z504⟩,⟨Z1405,Z5182,Z1405,Z1405⟩,⟨Z2235,(R Z6490 u64 64),Z2235,Z2235⟩,⟨Z3424,Z7567,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4671,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z5448,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),Z6833,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z189,Z4028,Z189,Z189⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4852,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u103 (R u87 Z2829 87) 103),Z7257,(R u103 (R u87 Z2829 87) 103),(R u103 (R u87 Z2829 87) 103)⟩⟩,⟨⟨Z376,Z4188,Z376,Z376⟩,⟨(R u93 Z1292 93),Z5050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u38 Z2046 38) 56),(R (R Z6313 u16 16) u80 80),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z7439 u16 16) u54 54) u80 80),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,Z4366,Z536,Z536⟩,⟨Z1425,Z5217,Z1425,Z1425⟩,⟨(R u108 Z2286 108),(R Z6566 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3488,(R Z7618 u54 54),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z900,Z4740,Z900,Z900⟩,⟨(R (R Z1631 u16 16) u64 64),Z5593,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R Z6869 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4070,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1136,Z4915,Z1136,Z1136⟩,⟨Z1854,Z6046,Z1854,Z1854⟩,⟨Z2942,(R (R Z7305 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z404 u80 80),Z4216,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1341,(R Z5081 u84 84),Z1341,Z1341⟩,⟨Z2133,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2133,Z2133⟩,⟨Z3300,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z559,Z4450,Z559,Z559⟩,⟨(R u29 Z1468 29),Z5262,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z6688 u54 54) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3568,(R Z7696 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u23 23),Z4772,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4104,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u87 Z1187 87),(R Z4941 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6146,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3026 124),(R Z7383 u54 54),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z476,(R Z4266 u84 84),Z476,Z476⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨Z3351,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z593,Z4496,Z593,Z593⟩,⟨(R u93 Z1491 93),(R Z5326 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6770,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3619,(R Z7758 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,Z4567,Z715,Z715⟩,⟨(R u93 Z1527 93),(R Z5402 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6810,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z163,Z3991,Z163,Z163⟩,⟨Z1003,Z4827,Z1003,Z1003⟩,⟨Z1800,Z5842,Z1800,Z1800⟩,⟨(R u113 Z2720 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),Z4151,(R u103 (R u87 Z346 87) 103),(R u103 (R u87 Z346 87) 103)⟩,⟨(R u56 Z1221 56),Z4996,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u103 Z2024 103),Z6270,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z509,Z4326,Z509,Z509⟩,⟨Z1409,(R Z5197 u84 84),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6510,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3434,(R Z7577 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z776,Z4690,Z776,Z776⟩,⟨(R u93 Z1583 93),Z5457,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z6839,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4046,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4861,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z1840 u44 44),Z6000,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2846 56),(R Z7278 u54 54),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z380,Z4195,Z380,Z380⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨(R u56 Z2050 56),(R (R Z6320 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R Z7444 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z543,Z4423,Z543,Z543⟩,⟨(R Z1437 u60 60),Z5240,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2302 45),(R Z6584 u54 54),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3500,(R Z7642 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z4750,Z907,Z907⟩,⟨Z1643,Z5602,Z1643,Z1643⟩,⟨(R u113 Z2555 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z4075,Z275,Z275⟩,⟨Z1142,Z4922,Z1142,Z1142⟩,⟨(R u108 Z1858 108),Z6066,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u62 Z2965 62),(R Z7342 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5090,Z1348,Z1348⟩,⟨(R (R Z2157 u44 44) u46 46),Z6358,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3318,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z563,Z4467,Z563,Z563⟩,⟨(R u29 Z1473 29),Z5292,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2328 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3575,(R Z7707 u54 54),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z980 87),Z4779,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7030 u54 54) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),Z4122,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨(R u87 Z1195 87),(R Z4951 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R Z6174 u16 16) u80 80),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u124 Z3031 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z488,(R Z4275 u84 84),Z488,Z488⟩,⟨Z1383,Z5137,Z1383,Z1383⟩,⟨Z2209,(R Z6432 u54 54),Z2209,Z2209⟩,⟨Z3359,(R Z7496 u54 54),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z601 108),Z4516,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1495 93),(R Z5345 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3642,Z7774,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z721 u80 80),Z4587,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z5432,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z6818,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z167,Z4006,Z167,Z167⟩,⟨Z1007,Z4837,Z1007,Z1007⟩,⟨Z1818,(R (R Z5970 u16 16) u80 80),Z1818,Z1818⟩,⟨(R (R Z2783 u102 102) u120 120),Z7216,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z357,Z4166,Z357,Z357⟩,⟨Z1241,Z5005,Z1241,Z1241⟩,⟨(R u103 Z2028 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7428 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨Z513,Z4332,Z513,Z513⟩,⟨Z1413,(R Z5203 u84 84),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6533,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3455,Z7585,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u87 Z1593 87) 93),Z5468,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u49 Z2524 49),(R Z6847 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4051,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1117 u54 54),Z4889,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u108 Z1846 108),Z6014,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R Z7293 u16 16) u80 80),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z386,Z4204,Z386,Z386⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z2074,(R (R (R Z6330 u16 16) u54 54) u80 80),Z2074,Z2074⟩,⟨(R Z3237 u61 61),(R (R Z7450 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z548,Z4428,Z548,Z548⟩,⟨Z1445,Z5247,Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R Z6597 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3512,(R Z7673 u54 54),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨(R Z930 u84 84),Z4755,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1654,Z5633,Z1654,Z1654⟩,⟨Z2575,(R (R Z6933 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z285,Z4080,Z285,Z285⟩,⟨Z1146,Z4927,Z1146,Z1146⟩,⟨(R u108 Z1862 108),Z6090,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z2988 124),(R Z7348 u54 54),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4251,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5096,Z1355,Z1355⟩,⟨(R u108 Z2164 108),Z6378,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3323,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z568,Z4475,Z568,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),Z5302,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2382,Z6755,Z2382,Z2382⟩,⟨Z3585,(R Z7729 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z991,(R Z4788 u84 84),Z991,Z991⟩,⟨Z1736,Z5711,Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R Z7158 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,(R Z4127 u84 84),Z328,Z328⟩,⟨(R u87 Z1199 87),Z4956,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6194,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3044,(R (R Z7405 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z496,(R Z4290 u84 84),Z496,Z496⟩,⟨Z1388,Z5143,Z1388,Z1388⟩,⟨(R Z2213 u44 44),Z6450,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,(R Z7507 u54 54),Z3386,Z3386⟩⟩,⟨⟨(R Z612 u80 80),Z4529,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5353 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R (R Z6783 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3649,(R (R Z7790 u54 54) u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),Z4654,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6828 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z180,Z4022,Z180,Z180⟩,⟨Z1042,Z4843,Z1042,Z1042⟩,⟨Z1824,Z5982,Z1824,Z1824⟩,⟨Z2787,Z7245,Z2787,Z2787⟩⟩,⟨⟨Z365,Z4171,Z365,Z365⟩,⟨(R u29 Z1260 29),Z5016,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R Z6308 u16 16) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3100 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z524,Z4349,Z524,Z524⟩,⟨Z1418,Z5211,Z1418,Z1418⟩,⟨(R u108 Z2281 108),(R Z6552 u54 54),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3462,Z7606,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4735 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1627 u16 16),Z5494,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2531 49),(R Z6855 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,(R Z4059 u84 84),Z247,Z247⟩,⟨Z1128,Z4908,Z1128,Z1128⟩,⟨Z1850,Z6034,Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z398,Z4210,Z398,Z398⟩,⟨Z1332,(R Z5075 u84 84),Z1332,Z1332⟩,⟨(R u109 Z2116 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3261,(R (R Z7455 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z555,Z4442,Z555,Z555⟩,⟨(R u124 Z1452 124),Z5253,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),(R Z6656 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3530,(R (R Z7681 u54 54) u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z4763,Z934,Z934⟩,⟨(R Z1658 u80 80),Z5653,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4094,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u87 Z1179 87),Z4936,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨Z3018,(R Z7357 u54 54),Z3018,Z3018⟩⟩,⟨⟨Z469,(R Z4261 u84 84),Z469,Z469⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R u108 Z2177 108),(R Z6398 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3333,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4490,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5317 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6761,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3615,Z7742,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,(R Z4794 u84 84),Z995,Z995⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨(R Z2652 u60 60),(R (R Z7188 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z332 87),Z4132,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,Z4965,Z1213,Z1213⟩,⟨(R u103 Z2009 103),Z6218,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z500,(R Z4294 u84 84),Z500,Z500⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨(R u108 Z2220 108),Z6462,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3401,(R Z7521 u64 64),Z3401,Z3401⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4535,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5366 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z6788 u16 16) u54 54) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3654,(R Z7808 u54 54),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R (R Z7836 u54 54) u64 64),(R u1 Z4 1)⟩,⟨(R Z692 u16 16),Z4552,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5376 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u108 Z2473 108),(R Z6805 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z160,(R Z3986 u84 84),Z160,Z160⟩,⟨Z1000,Z4807,Z1000,Z1000⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u113 Z2708 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z4146,(R u103 (R u87 Z342 87) 103),(R u103 (R u87 Z342 87) 103)⟩,⟨Z1218,Z4990,Z1218,Z1218⟩,⟨(R u103 Z2016 103),Z6246,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3087 124),(R (R (R Z7418 u16 16) u54 54) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z506,Z4318,Z506,Z506⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨Z2241,(R Z6492 u64 64),Z2241,Z2241⟩,⟨Z3427,Z7570,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4672,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5449,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z6834 u54 54),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4029,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1076 93),Z4853,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5994,Z1834,Z1834⟩,⟨(R u87 Z2831 87),Z7259,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4190 u84 84),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),(R Z5057 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2047 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R Z7440 u16 16) u80 80),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,Z4367,Z539,Z539⟩,⟨Z1427,Z5221,Z1427,Z1427⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6570,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3489,Z7635,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4744,Z901,Z901⟩,⟨(R (R Z1632 u16 16) u64 64),Z5597,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6873 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u38 Z265 38),Z4071,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1137,Z4916,Z1137,Z1137⟩,⟨(R u108 Z1855 108),Z6050,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z405 u80 80),Z4226,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1344,(R Z5083 u84 84),Z1344,Z1344⟩,⟨Z2136,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2136,Z2136⟩,⟨(R u124 Z3309 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z560,Z4451,Z560,Z560⟩,⟨(R u29 Z1469 29),Z5263,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3570,Z7697,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z960,Z4773,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5667,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4118,Z300,Z300⟩,⟨(R u87 Z1190 87),(R Z4942 u84 84),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u38 Z1925 38),Z6154,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z3028 124),(R Z7387 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z478,(R Z4270 u84 84),Z478,Z478⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨Z2187,Z6414,Z2187,Z2187⟩,⟨Z3352,Z7489,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z595 108),Z4510,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1492 93),(R Z5340 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6771,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3620,(R (R Z7762 u54 54) u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z718 u80 80),Z4568,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5403 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),Z6812,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z164,Z3998,Z164,Z164⟩,⟨Z1004,Z4831,Z1004,Z1004⟩,⟨(R u103 Z1808 103),Z5846,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2731,(R (R Z7200 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨(R u87 Z1229 87),Z4997,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u103 Z2025 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7424 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z510,Z4327,Z510,Z510⟩,⟨Z1410,(R Z5198 u84 84),Z1410,Z1410⟩,⟨(R u108 Z2272 108),Z6512,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3451,Z7580,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z830,Z4691,Z830,Z830⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5458,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u113 Z2519 113),Z6840,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z4047,Z194,Z194⟩,⟨Z1095,Z4863,Z1095,Z1095⟩,⟨(R Z1843 u44 44),Z6006,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u56 Z2847 56),Z7280,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z382,Z4196,Z382,Z382⟩,⟨Z1311,Z5062,Z1311,Z1311⟩,⟨(R u103 Z2061 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3211,(R (R Z7445 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z544,Z4424,Z544,Z544⟩,⟨Z1440,Z5241,Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3501,(R Z7647 u54 54),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z4751,Z926,Z926⟩,⟨Z1647,Z5603,Z1647,Z1647⟩,⟨(R u113 Z2556 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z4077,Z276,Z276⟩,⟨Z1143,Z4924,Z1143,Z1143⟩,⟨(R u108 Z1859 108),Z6070,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2970 u60 60),Z7343,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4235,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,Z5091,Z1350,Z1350⟩,⟨(R (R Z2158 u44 44) u46 46),Z6362,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3319,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z564,Z4468,Z564,Z564⟩,⟨(R u29 Z1474 29),Z5293,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z6750,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3578,(R Z7718 u54 54),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z981 87),Z4783,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u38 Z1723 38),Z5697,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2614 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z324 u23 23) u39 39),Z4123,(R (R Z324 u23 23) u39 39),(R (R Z324 u23 23) u39 39)⟩,⟨(R u87 Z1196 87),Z4953,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6176 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u124 Z3032 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z489,(R Z4276 u84 84),Z489,Z489⟩,⟨Z1384,Z5138,Z1384,Z1384⟩,⟨(R Z2210 u44 44),Z6434,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,(R Z7500 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u108 Z606 108),Z4526,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1496 93),(R Z5347 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3644,(R Z7775 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z4588,Z722,Z722⟩,⟨(R u93 Z1534 93),Z5433,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),Z6823,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z172,Z4008,Z172,Z172⟩,⟨Z1008,Z4838,Z1008,Z1008⟩,⟨Z1819,(R (R Z5972 u16 16) u80 80),Z1819,Z1819⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7219,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z359,Z4167,Z359,Z359⟩,⟨(R (R Z1253 u84 84) u120 120),Z5006,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u103 Z2029 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3096 124),(R (R (R Z7429 u16 16) u54 54) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z518,Z4342,Z518,Z518⟩,⟨Z1414,(R Z5207 u84 84),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6534,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3456,(R Z7587 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4708,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u87 Z1594 87) 93),Z5488,(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u49 Z2525 49),Z6848,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4054,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1118 u54 54),Z4893,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1847,(R Z6026 u64 64),Z1847,Z1847⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z7295 u16 16) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z391,Z4206,Z391,Z391⟩,⟨Z1327,Z5068,Z1327,Z1327⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6332 u16 16) u54 54) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3242,(R (R Z7451 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z550,Z4430,Z550,Z550⟩,⟨(R u124 Z1446 124),Z5248,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2315 109),Z6606,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3521,Z7675,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z931 u84 84),Z4757,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),Z5638,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z287,Z4082,Z287,Z287⟩,⟨Z1147,Z4930,Z1147,Z1147⟩,⟨Z1863,Z6106,Z1863,Z1863⟩,⟨(R Z2997 u126 126),(R Z7352 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,Z4252,Z455,Z455⟩,⟨Z1356,Z5097,Z1356,Z1356⟩,⟨Z2170,(R Z6384 u54 54),Z2170,Z2170⟩,⟨Z3325,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z573,Z4476,Z573,Z573⟩,⟨(R u93 Z1484 93),Z5306,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6756,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3589,Z7733,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,(R Z4789 u84 84),Z992,Z992⟩,⟨(R Z1759 u102 102),Z5712,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2628,(R (R Z7173 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z329 87),(R Z4128 u84 84),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1200 87),Z4959,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u103 Z2004 103),Z6198,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3051,(R (R (R Z7406 u16 16) u54 54) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z497,(R Z4291 u84 84),Z497,Z497⟩,⟨Z1389,Z5147,Z1389,Z1389⟩,⟨(R Z2214 u44 44),Z6452,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3390,(R Z7511 u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z5358 u84 84),Z1500,Z1500⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3651,(R Z7803 u54 54),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4655,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),Z5442,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6829,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z182,Z4025,Z182,Z182⟩,⟨(R u29 Z1050 29),Z4844,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5984,Z1825,Z1825⟩,⟨(R u56 Z2789 56),(R Z7247 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z366,Z4172,Z366,Z366⟩,⟨(R u93 Z1281 93),Z5037,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u38 Z2043 38),(R (R Z6309 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z525,Z4350,Z525,Z525⟩,⟨Z1419,Z5212,Z1419,Z1419⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6554,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3463,(R Z7607 u54 54),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4736,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1628 u64 64),Z5498,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),Z6857,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z250,(R Z4060 u84 84),Z250,Z250⟩,⟨Z1132,Z4909,Z1132,Z1132⟩,⟨Z1851,Z6038,Z1851,Z1851⟩,⟨(R u113 Z2927 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z400 u80 80),Z4211,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1333,(R Z5076 u84 84),Z1333,Z1333⟩,⟨(R u109 Z2121 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3263,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z556,Z4443,Z556,Z556⟩,⟨(R u124 Z1455 124),Z5257,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3531,Z7689,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z4767,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4095,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1180 87),(R Z4937 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6122,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z3019,Z7371,Z3019,Z3019⟩⟩,⟨⟨Z471,(R Z4262 u84 84),Z471,Z471⟩,⟨Z1360,Z5121,Z1360,Z1360⟩,⟨(R u108 Z2178 108),(R Z6400 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3335,(R (R Z7484 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4492,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5320 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R Z6763 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3616,(R Z7743 u54 54),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,⟨Z996,(R Z4798 u84 84),Z996,Z996⟩,⟨(R Z1763 u102 102),Z5737,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u124 Z2662 124),(R (R Z7189 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u87 Z334 87),Z4138,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u56 Z1214 56),Z4979,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u103 Z2010 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3083 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z501,(R Z4295 u84 84),Z501,Z501⟩,⟨Z1396,Z5156,Z1396,Z1396⟩,⟨(R u108 Z2223 108),Z6470,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3403,(R Z7552 u54 54),Z3403,Z3403⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5367 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6790 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3656,(R Z7809 u54 54),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,(R (R Z7845 u54 54) u64 64),(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4562,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5377 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u108 Z2478 108),Z6806,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z161,(R Z3988 u84 84),Z161,Z161⟩,⟨Z1001,Z4808,Z1001,Z1001⟩,⟨(R u103 Z1796 103),Z5782,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2713 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4147,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u56 Z1219 56),Z4991,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u103 Z2021 103),Z6258,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z7421 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z507,Z4319,Z507,Z507⟩,⟨Z1407,(R Z5193 u84 84),Z1407,Z1407⟩,⟨(R u108 Z2269 108),Z6498,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3432,Z7572,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4675,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5453,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u113 Z2516 113),Z6836,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4031,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1077 93),Z4854,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨(R u103 (R u87 Z2832 87) 103),Z7266,(R u103 (R u87 Z2832 87) 103),(R u103 (R u87 Z2832 87) 103)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4191 u84 84),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1299 93),Z5058,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,(R (R Z6316 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7442 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,Z4368,Z541,Z541⟩,⟨Z1430,Z5235,Z1430,Z1430⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6572,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3495,Z7637,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z905,Z4745,Z905,Z905⟩,⟨Z1637,Z5598,Z1637,Z1637⟩,⟨(R u113 Z2553 113),(R Z6874 u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u38 Z266 38),Z4073,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1139,Z4920,Z1139,Z1139⟩,⟨Z1856,Z6054,Z1856,Z1856⟩,⟨(R u62 Z2952 62),Z7324,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4227,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1345,(R Z5087 u84 84),Z1345,Z1345⟩,⟨Z2144,Z6350,Z2144,Z2144⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R (R Z7463 u16 16) u54 54) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z561,Z4452,Z561,Z561⟩,⟨(R u29 Z1470 29),Z5267,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3572,(R Z7704 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z962 u23 23),Z4777,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5671,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z305,Z4119,Z305,Z305⟩,⟨(R u87 Z1192 87),(R Z4946 u84 84),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u38 Z1931 38),Z6156,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u124 Z3029 124),(R (R Z7391 u54 54) u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z483,(R Z4272 u84 84),Z483,Z483⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨Z2189,Z6418,Z2189,Z2189⟩,⟨Z3353,Z7490,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4511,Z599,Z599⟩,⟨(R u93 Z1493 93),(R Z5341 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6773,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3633,Z7770,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z719 u80 80),Z4571,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5407 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2498 49),(R Z6813 u54 54),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z165,Z4002,Z165,Z165⟩,⟨Z1005,Z4832,Z1005,Z1005⟩,⟨(R u103 Z1809 103),Z5856,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,Z4162,Z354,Z354⟩,⟨(R u87 Z1230 87),Z5001,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u103 Z2026 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3093 124),(R (R Z7425 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z511,Z4328,Z511,Z511⟩,⟨Z1411,(R Z5201 u84 84),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6516 u54 54),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3452,Z7582,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1591 93),Z5459,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2520 113),Z6842,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4048,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,Z4884,Z1098,Z1098⟩,⟨(R Z1844 u44 44),Z6008,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2850 56),(R (R Z7286 u54 54) u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z383,Z4202,Z383,Z383⟩,⟨Z1321,Z5063,Z1321,Z1321⟩,⟨(R u103 Z2063 103),(R (R Z6328 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7447 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z545,Z4426,Z545,Z545⟩,⟨Z1442,Z5242,Z1442,Z1442⟩,⟨(R u45 Z2306 45),Z6590,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3505,(R Z7655 u54 54),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,(R Z4752 u84 84),Z927,Z927⟩,⟨Z1650,Z5607,Z1650,Z1650⟩,⟨(R u113 Z2557 113),Z6921,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z281,Z4078,Z281,Z281⟩,⟨Z1144,Z4925,Z1144,Z1144⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R u124 Z2976 124),Z7344,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5092,Z1353,Z1353⟩,⟨(R (R Z2159 u44 44) u46 46),Z6366,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3320,(R (R Z7476 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z565,Z4471,Z565,Z565⟩,⟨(R u29 Z1475 29),Z5297,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2359 109),Z6753,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3581,(R Z7722 u64 64),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u84 84),(R Z4784 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u38 Z1729 38),Z5701,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2615 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z325 u23 23) u39 39),Z4124,(R (R Z325 u23 23) u39 39),(R (R Z325 u23 23) u39 39)⟩,⟨(R u87 Z1197 87),Z4954,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6178,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u124 Z3034 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z491,(R Z4286 u84 84),Z491,Z491⟩,⟨Z1385,Z5141,Z1385,Z1385⟩,⟨(R Z2211 u44 44),(R Z6446 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3384,Z7501,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z607 108),Z4527,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1497 93),(R Z5351 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6781 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3645,(R Z7782 u54 54),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z724,Z4650,Z724,Z724⟩,⟨Z1553,Z5436,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6824 u54 54),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z4011,Z176,Z176⟩,⟨Z1009,Z4839,Z1009,Z1009⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R (R Z2785 u102 102) u126 126),Z7224,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z360,Z4168,Z360,Z360⟩,⟨Z1254,Z5007,Z1254,Z1254⟩,⟨Z2030,(R (R Z6304 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7432 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨Z519,Z4343,Z519,Z519⟩,⟨Z1415,Z5209,Z1415,Z1415⟩,⟨(R u108 Z2279 108),Z6538,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3458,Z7589,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4733,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),Z5489,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),Z6850,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4055,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u54 54),Z4897,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1848,(R Z6028 u64 64),Z1848,Z1848⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7296 u16 16) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z392,Z4207,Z392,Z392⟩,⟨Z1328,Z5072,Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R (R Z6334 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3259,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z551,Z4431,Z551,Z551⟩,⟨(R u124 Z1449 124),Z5251,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6614,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3527,(R Z7678 u54 54),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z932 u84 84),Z4761,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1656 u80 80),Z5642,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2578 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z4083,Z290,Z290⟩,⟨(R u87 Z1175 87),Z4931,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u108 Z1864 108),(R (R Z6110 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2999,Z7354,Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4254 u84 84),Z459,Z459⟩,⟨Z1357,Z5101,Z1357,Z1357⟩,⟨Z2171,Z6386,Z2171,Z2171⟩,⟨Z3326,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z579,Z4486,Z579,Z579⟩,⟨(R u93 Z1485 93),(R Z5314 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6758,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,(R Z4792 u84 84),Z993,Z993⟩,⟨(R Z1760 u102 102),Z5716,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2641 56),Z7180,(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u103 Z330 103),Z4130,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1201,Z4960,Z1201,Z1201⟩,⟨(R u103 Z2007 103),Z6202,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3079 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z498,(R Z4292 u84 84),Z498,Z498⟩,⟨Z1390,Z5150,Z1390,Z1390⟩,⟨(R u108 Z2217 108),Z6454,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3395,Z7516,Z3395,Z3395⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4532,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5362 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6785 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3652,Z7806,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5443,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),Z6830,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z4026,Z185,Z185⟩,⟨(R u29 Z1051 29),Z4848,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1828,Z5986,Z1828,Z1828⟩,⟨(R u56 Z2792 56),Z7248,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z369,Z4186,Z369,Z369⟩,⟨(R u93 Z1286 93),Z5042,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z6310 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z530,Z4351,Z530,Z530⟩,⟨Z1421,Z5215,Z1421,Z1421⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6558,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3465,Z7609,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4738,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z5502,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6858 u54 54),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z4062,Z261,Z261⟩,⟨Z1133,Z4910,Z1133,Z1133⟩,⟨(R u108 Z1852 108),(R (R Z6042 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2933 113),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z402,Z4212,Z402,Z402⟩,⟨Z1335,(R Z5077 u84 84),Z1335,Z1335⟩,⟨(R u109 Z2122 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3296 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z557,Z4446,Z557,Z557⟩,⟨(R u124 Z1458 124),Z5258,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),(R Z6672 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3563,Z7691,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u23 23),Z4769,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5657,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4099,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u87 Z1181 87),(R Z4939 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6134,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R Z3022 u60 60),(R Z7372 u54 54),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z472,(R Z4263 u84 84),Z472,Z472⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨Z2179,Z6402,Z2179,Z2179⟩,⟨Z3337,(R (R Z7486 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4494,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1489 93),(R Z5321 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3617,(R Z7747 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z146,Z3980,Z146,Z146⟩,⟨Z997,Z4800,Z997,Z997⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u124 Z2668 124),(R (R Z7191 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4139,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1215,Z4980,Z1215,Z1215⟩,⟨(R u103 Z2011 103),(R (R Z6234 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z7412 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z502,(R Z4296 u84 84),Z502,Z502⟩,⟨Z1400,Z5173,Z1400,Z1400⟩,⟨(R u108 Z2224 108),Z6472,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3417,(R (R Z7560 u54 54) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4549,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5368 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 Z2466 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3671,(R (R Z7811 u54 54) u64 64),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R (R Z7847 u54 54) u64 64),(R u1 Z18 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4563,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5398 u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2485 u80 80),Z6807,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z162,Z3990,Z162,Z162⟩,⟨Z1002,Z4812,Z1002,Z1002⟩,⟨(R u103 Z1798 103),Z5838,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),Z4148,(R u103 (R u87 Z345 87) 103),(R u103 (R u87 Z345 87) 103)⟩,⟨(R u56 Z1220 56),Z4995,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u103 Z2022 103),Z6262,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3089 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z508,Z4322,Z508,Z508⟩,⟨Z1408,(R Z5195 u84 84),Z1408,Z1408⟩,⟨(R u108 Z2270 108),Z6502,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3433,(R Z7573 u54 54),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z774 u80 80),Z4676,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5454,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),(R Z6838 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4032,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4858,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1839 u44 44),Z5998,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u103 (R u87 Z2833 87) 103),(R Z7267 u54 54),(R u103 (R u87 Z2833 87) 103),(R u103 (R u87 Z2833 87) 103)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4192 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1304,Z5060,Z1304,Z1304⟩,⟨(R u56 Z2049 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4422,Z542,Z542⟩,⟨(R Z1435 u60 60),Z5236,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2290 108),Z6578,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3498,Z7640,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4746,Z906,Z906⟩,⟨Z1641,Z5601,Z1641,Z1641⟩,⟨(R u113 Z2554 113),(R Z6875 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4074,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1140,(R Z4921 u84 84),Z1140,Z1140⟩,⟨Z1857,Z6062,Z1857,Z1857⟩,⟨(R u62 Z2963 62),(R Z7338 u54 54),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z429,Z4231,Z429,Z429⟩,⟨Z1347,Z5089,Z1347,Z1347⟩,⟨Z2156,Z6354,Z2156,Z2156⟩,⟨Z3317,(R (R Z7466 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z562,Z4466,Z562,Z562⟩,⟨(R u29 Z1471 29),Z5272,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R Z6743 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3574,Z7706,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z979 87),Z4778,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5688,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7011 u54 54),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z321 u23 23),Z4120,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R Z4947 u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u38 Z1937 38),(R (R Z6173 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u124 Z3030 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z486,(R Z4274 u84 84),Z486,Z486⟩,⟨Z1381,Z5133,Z1381,Z1381⟩,⟨Z2206,Z6426,Z2206,Z2206⟩,⟨Z3357,Z7495,Z3357,Z3357⟩⟩,⟨⟨(R u108 Z600 108),Z4512,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1494 93),(R Z5342 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2420 109),(R Z6778 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3639,(R Z7771 u54 54),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z720 u80 80),Z4572,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5411 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6817 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z166,Z4003,Z166,Z166⟩,⟨Z1006,Z4833,Z1006,Z1006⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨(R (R Z2782 u120 120) u126 126),Z7212,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z356,Z4163,Z356,Z356⟩,⟨(R u87 Z1235 87),Z5002,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u103 Z2027 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z7426 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z512,Z4331,Z512,Z512⟩,⟨Z1412,(R Z5202 u84 84),Z1412,Z1412⟩,⟨(R u108 Z2275 108),(R Z6532 u64 64),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3454,(R Z7583 u54 54),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1592 93),Z5463,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z6843 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,Z4888,Z1107,Z1107⟩,⟨Z1845,(R Z6012 u54 54),Z1845,Z1845⟩,⟨(R u56 Z2859 56),(R Z7291 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z385,Z4203,Z385,Z385⟩,⟨Z1322,Z5066,Z1322,Z1322⟩,⟨(R u103 Z2065 103),(R (R (R Z6329 u16 16) u54 54) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7448 u16 16) u54 54) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4427,Z546,Z546⟩,⟨(R u124 Z1443 124),Z5246,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6593,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3506,(R Z7662 u54 54),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3855,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z929,Z4753,Z929,Z929⟩,⟨(R Z1653 u80 80),Z5612,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z284,Z4079,Z284,Z284⟩,⟨Z1145,Z4926,Z1145,Z1145⟩,⟨(R u108 Z1861 108),Z6086,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z2987 124),Z7345,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4250,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5095,Z1354,Z1354⟩,⟨(R Z2161 u46 46),Z6368,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R (R Z7477 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z567,Z4472,Z567,Z567⟩,⟨(R u29 Z1477 29),Z5298,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6754,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3582,(R (R Z7726 u54 54) u64 64),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R Z4787 u84 84),Z990,Z990⟩,⟨(R u38 Z1730 38),Z5710,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2616 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z326 u23 23) u39 39),(R Z4126 u84 84),(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,⟨(R u87 Z1198 87),Z4955,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6186,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u124 Z3035 124),(R (R Z7403 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z492,(R Z4288 u84 84),Z492,Z492⟩,⟨Z1386,Z5142,Z1386,Z1386⟩,⟨(R Z2212 u44 44),(R Z6448 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩,⟨⟨(R u108 Z611 108),Z4528,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1498 93),(R Z5352 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3647,(R Z7786 u64 64),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z745 u16 16),Z4651,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5437,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6826,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z4012,Z178,Z178⟩,⟨Z1010,Z4842,Z1010,Z1010⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7240,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z363,Z4170,Z363,Z363⟩,⟨(R u29 Z1255 29),Z5011,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u38 Z2041 38),(R (R Z6306 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z522,Z4346,Z522,Z522⟩,⟨Z1416,Z5210,Z1416,Z1416⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6546,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3460,Z7597,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4734,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5493,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6851 u54 54),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,(R Z4058 u84 84),Z244,Z244⟩,⟨(R Z1121 u54 54),Z4906,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u108 Z1849 108),Z6030,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7297 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z395,Z4208,Z395,Z395⟩,⟨Z1330,(R Z5073 u84 84),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3260,(R (R Z7453 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z554,Z4432,Z554,Z554⟩,⟨Z1451,Z5252,Z1451,Z1451⟩,⟨(R u109 Z2317 109),(R Z6626 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,(R Z7679 u54 54),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z933 u84 84),Z4762,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1657 u80 80),Z5646,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4084,Z294,Z294⟩,⟨(R u87 Z1177 87),Z4932,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1867,(R (R Z6112 u16 16) u80 80),Z1867,Z1867⟩,⟨Z3011,Z7356,Z3011,Z3011⟩⟩,⟨⟨Z465,(R Z4256 u84 84),Z465,Z465⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R u108 Z2176 108),Z6392,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3331,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z586 u16 16),Z4487,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5316 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6759 u54 54),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3614,(R Z7740 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z994,(R Z4793 u84 84),Z994,Z994⟩,⟨(R Z1761 u102 102),Z5732,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2647 56),(R Z7187 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,Z4131,Z331,Z331⟩,⟨Z1212,Z4961,Z1212,Z1212⟩,⟨(R u103 Z2008 103),Z6210,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3080 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z499,(R Z4293 u84 84),Z499,Z499⟩,⟨Z1394,Z5151,Z1394,Z1394⟩,⟨(R u108 Z2219 108),Z6458,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3399,(R Z7517 u54 54),Z3399,Z3399⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4534,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5363 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6787 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3653,(R Z7807 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z750,Z4670,Z750,Z750⟩,⟨(R u29 Z1566 29),Z5444,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z6831,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4027,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1065 u23 23),Z4849,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1830,Z5988,Z1830,Z1830⟩,⟨(R u87 Z2828 87),Z7249,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z372,Z4187,Z372,Z372⟩,⟨(R u93 Z1287 93),Z5046,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u38 Z2045 38),(R (R Z6312 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,Z4352,Z531,Z531⟩,⟨Z1424,Z5216,Z1424,Z1424⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6561,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3467,Z7610,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4739,Z894,Z894⟩,⟨(R (R Z1630 u16 16) u64 64),Z5587,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6862 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4064,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1134,Z4911,Z1134,Z1134⟩,⟨(R u108 Z1853 108),(R (R Z6044 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2934 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z403 u80 80),Z4215,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1336,(R Z5078 u84 84),Z1336,Z1336⟩,⟨(R u109 Z2128 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3297 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z558,Z4447,Z558,Z558⟩,⟨(R Z1460 u84 84),Z5261,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2321 109),(R Z6680 u54 54),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3566,(R Z7692 u54 54),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z958 u23 23),Z4771,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4103,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u87 Z1184 87),(R Z4940 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6138,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z3024 u60 60),(R Z7376 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z475,(R Z4265 u84 84),Z475,Z475⟩,⟨Z1369,Z5126,Z1369,Z1369⟩,⟨Z2180,Z6406,Z2180,Z2180⟩,⟨Z3339,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4495,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1490 93),(R Z5322 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6769,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3618,(R Z7754 u54 54),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3982,Z158,Z158⟩,⟨Z998,Z4801,Z998,Z998⟩,⟨(R Z1786 u39 39),Z5742,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7192 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z4142,(R u103 (R u87 Z336 87) 103),(R u103 (R u87 Z336 87) 103)⟩,⟨(R u56 Z1216 56),Z4985,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2013 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3085 124),(R (R Z7413 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z503,(R Z4310 u84 84),Z503,Z503⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨Z3422,(R Z7563 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4550,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5372 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u108 Z2467 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3672,(R Z7833 u54 54),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31121 ok31121)
