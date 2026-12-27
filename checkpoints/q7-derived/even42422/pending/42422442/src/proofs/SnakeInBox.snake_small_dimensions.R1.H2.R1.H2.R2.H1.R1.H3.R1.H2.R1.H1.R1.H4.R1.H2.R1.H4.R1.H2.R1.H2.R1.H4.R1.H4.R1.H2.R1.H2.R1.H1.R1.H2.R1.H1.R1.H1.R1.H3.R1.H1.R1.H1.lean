import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 7526983236581629083676) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575583) (lf 91269867290656) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 9076770944255903072278) (lf 7315726437) (lf 7315726437))) (node (node (lf 1122439) (lf 3506491) (lf 1122439) (lf 1122439)) (node (lf 90673421184014633310388236) (lf 7527136365566029725736) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 108862053597232) (lf 1679437) (lf 1679437)) (node (lf 62129722712109) (lf 747687701318516772) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5570207763) (lf 3228009) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 131955623329876) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1098987171132375110) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990184) (lf 130849266335792) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 1130537656284774412) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 1153049057083326472) (lf 2056395) (lf 2056395)) (lf 1693417238545760312))) (node (node (node (lf 2483101701) (lf 3473695) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 100066027552796) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115624304824) (lf 138005219033120) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 1044926379994693664) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3162439) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349415) (lf 138549740404776) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 138005219033136) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 140748494602276) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836931262867980292) (lf 3375481) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 85221278220296) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748167) (lf 17181925456) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329415221) (lf 1098979471933440056) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1302559) (lf 112161863598126) (lf 1302559) (lf 1302559)) (node (lf 417835) (lf 85221681266702) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 747675606019473422) (lf 16980386013) (lf 16980386013)) (lf 141304224653533))) (node (node (node (lf 13221798021) (lf 3457321) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 131951865233436) (lf 92919941079177) (lf 92919941079177)) (node (lf 125908377247941) (lf 1062939682415673380) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 140749836845088) (lf 16577798375) (lf 16577798375))) (node (node (lf 13758603405) (lf 3244369) (lf 13758603405) (lf 13758603405)) (node (lf 131404458745999) (lf 8855392014166615818286) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 1130534360702631992) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211047) (lf 1044925280483409956) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087519248516) (lf 94568469331996) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 1044920334828765192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1777753) (lf 140754334580840) (lf 1777753) (lf 1777753)) (node (lf 1135041812513849524) (lf 1062977062656868432) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 53330676293661) (lf 112162400469046) (lf 53330676293661) (lf 53330676293661)) (node (lf 2056347) (lf 137998641790996) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 8781388847497343172622) (lf 15101321375) (lf 15101321375)) (lf 1157563658807279808))) (node (node (node (lf 13355786375) (lf 3309875) (lf 13355786375) (lf 13355786375)) (node (lf 3154485291) (lf 8855301933377975222302) (lf 3154485291) (lf 3154485291)) (node (lf 15637995657) (lf 1044926383417786406) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 1062968266563715104) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480967) (lf 3490139) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132681343016) (lf 117660629778496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327403610181) (lf 1130534361507938372) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856913489) (lf 972868784883105830) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145159) (lf 105563719991326) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968418983) (lf 85221546786828) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007699) (lf 140754334679156) (lf 1007699) (lf 1007699)) (node (lf 135805122822326) (lf 9076870070726705397868) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810742502202318980) (lf 138552156323916) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980123837) (lf 1098963531162615828) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 1098959680724140052) (lf 123709958095064) (lf 123709958095064)) (lf 3227913)))) (node (node (node (node (lf 155659) (lf 3326229) (lf 155659) (lf 155659)) (node (lf 127005338427527) (lf 86871887822876) (lf 127005338427527) (lf 127005338427527)) (node (lf 864796144030826654) (lf 138001997414432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852630117) (lf 1153056754604359702) (lf 7852630117) (lf 7852630117))) (node (node (lf 1384585) (lf 3408193) (lf 1384585) (lf 1384585)) (node (lf 130303739125925) (lf 7896125290236420390952) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 118757658394672) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 8781397866791225835556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013707411) (lf 3244397) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 138553498501216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 140750777180230) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 1108004263508508720) (lf 1990771) (lf 1990771))) (node (node (lf 51129505521677) (lf 98967589650476) (lf 51129505521677) (lf 51129505521677)) (node (lf 101717107974313) (lf 738675560569667598) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510321749) (lf 1062926485121400844) (lf 6510321749) (lf 6510321749)) (lf 2072827))) (node (node (node (lf 4630618117) (lf 3244321) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061861) (lf 9298023790048298139676) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922744) (lf 90170355744804) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 5369102368) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 3293511) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 61026184060967) (lf 105564659515436) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097415308) (lf 1130511270958104632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 7305793448880598712356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460757) (lf 85221278351368) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441649815) (lf 1071975468972752984) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 9002983986652628320312) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798350) (lf 131953073193006) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548459) (lf 1130531059349127182) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1071934784021987342) (lf 14832803997) (lf 14832803997)) (lf 9445872513900345000124))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 128104447402121) (lf 7084306415907579953182) (lf 128104447402121) (lf 128104447402121)) (node (lf 6912925767) (lf 140748495478820) (lf 6912925767) (lf 6912925767)) (node (lf 16040911047) (lf 140750642249760) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071961176664260750) (lf 9298167918430513791028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 140754334187576) (lf 7718215763) (lf 7718215763)) (node (lf 132507192090799) (lf 1107975676206120996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832446984211) (lf 105563585773596) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855638) (lf 1071941932593037320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 1130537662727225452) (lf 6510288981) (lf 6510288981)) (node (lf 7986896983) (lf 1108015258624950352) (lf 7986896983) (lf 7986896983))) (node (node (lf 1297089473536073756) (lf 138550679928886) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 4362575917) (lf 1130511268542185492) (lf 4362575917) (lf 4362575917)) (node (lf 53332690018385) (lf 1153012773601722382) (lf 53332690018385) (lf 53332690018385)) (lf 3219847))) (node (node (node (lf 11208417415) (lf 3522869) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 15638143113) (lf 1071947981182058534) (lf 15638143113) (lf 15638143113)) (node (lf 1925227) (lf 140751984590880) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 3408225) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 8265096220299510841420) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1130538759554515012) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129722695729) (lf 1107976775717748774) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 123155906297886) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 882790748511567884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 972852292208558088) (lf 1827037) (lf 1827037)) (lf 7986913337)) (node (node (lf 1026919682631049348) (lf 138552693194836) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652184) (lf 82468741054486) (lf 140752589652184) (lf 140752589652184)) (lf 3358987)))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 1204357) (lf 1204357)) (node (lf 1035927981128999046) (lf 92369446043676) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 96716463925156082222497824) (lf 127553751547936) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852564517) (lf 891802890870751264) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 112161460944936) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 129752774836272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 891802890870849572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3375473) (lf 14161436819) (lf 14161436819)) (node (lf 101716973740197) (lf 130852286586990) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 138004279394384) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662547) (lf 140753058463792) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 116559775957036) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717040857256) (lf 85221681004558) (lf 101717040857256) (lf 101717040857256)) (node (lf 6241820749) (lf 7969732107153134878732) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347548))) (node (node (node (lf 9463472261) (lf 3227941) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 7896161312436369653788) (lf 57728185999397) (lf 57728185999397)) (node (lf 1459221260487196741) (lf 891802896575283236) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 7047274535) (lf 130849266073632) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 3490125) (lf 11610988683) (lf 11610988683)) (node (lf 61026049777679) (lf 8855401020266358947884) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 138001057972280) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007368016167116) (lf 7969885242734605287460) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108525670533) (lf 3416479) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 882790748243132424) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1062977065811017832) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576181) (lf 9076861034940148318264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771350710796430) (lf 105565196386356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 1130534357884059662) (lf 1564843) (lf 1564843)) (node (lf 9298167940976408625308) (lf 738668407435853838) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224686273))) (node (node (node (lf 2617368583) (lf 3408175) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160329) (lf 7084324430306089467934) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430036103) (lf 882796796832153638) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 140750776483872) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 3424599) (lf 2080497675) (lf 2080497675)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 16309199059) (lf 138001863278660) (lf 16309199059) (lf 16309199059)) (node (lf 1080995317913796782) (lf 8781623046772594769956) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256777031044682629126) (lf 123155772080156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107957911) (lf 1107970729612066824) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272279) (lf 1130538762238869612) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 9076861052532334362712) (lf 7986667575) (lf 7986667575))) (node (node (lf 10773348923201055662084) (lf 117660629778496) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4094074909) (lf 137998642053140) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 9076861011850404134926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 131951999451166) (lf 1417261) (lf 1417261)) (node (lf 1044953874094915720) (lf 1107976778201088038) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040960235) (lf 140753058463776) (lf 16040960235) (lf 16040960235))) (node (node (lf 9530605704) (lf 3514795) (lf 9530605704) (lf 9530605704)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 138001997496390) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312605488510992432) (lf 9076861025044543668262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 237595) (lf 94569274638376) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 137998105182220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 738665108900970504) (lf 1810587) (lf 1810587)) (lf 7852597337)) (node (node (lf 10847144912193109426215) (lf 138552827412566) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4362592311) (lf 1130512368188047382) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 738672805482364950) (lf 1892581) (lf 1892581)) (lf 3490059)))) (node (node (node (node (lf 80273610948740) (lf 3522845) (lf 80273610948740) (lf 80273610948740)) (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806208975238511067168) (lf 138005084799008) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15638241477) (lf 140748494503968) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763674252) (lf 117659019165736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 138004682096688) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1062939679261065252) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46731190509587) (lf 3506545) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 698139315229851656) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 138004682096720) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 1099009158747635760) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 1409068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499755) (lf 882790748645785614) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 9076870017950147264524) (lf 6241755165) (lf 6241755165)) (lf 114852565098911132447113276))) (node (node (node (lf 11074117765) (lf 3211559) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 9298122869240100470812) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295867589) (lf 90168208523300) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 972878680487821344) (lf 7986798663) (lf 7986798663))) (node (node (lf 10537246853) (lf 3457359) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 131952938975276) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879407054862) (lf 1130531062167699512) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9298226494919463764140) (lf 9002902910864219226148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954848892909928580) (lf 3539325) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638441930791) (lf 85221278613512) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571222) (lf 1099005862830047336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 1153040265150922822) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 131953475846196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466523) (lf 738675560972320788) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 738668409583337486) (lf 778327) (lf 778327)) (lf 141304157569216))) (node (node (node (lf 4765048839) (lf 3178801) (lf 4765048839) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 98966650126366) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15637995717) (lf 91269867634726) (lf 15637995717) (lf 15637995717)) (node (lf 13282160193960349040680) (lf 130849266335776) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154370575) (lf 3277145) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605737) (lf 8855392024062220468288) (lf 35737416605737) (lf 35737416605737)) (node (lf 1089988771796639890) (lf 1130531062973005892) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1974385) (lf 9076861023945032040484) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 92369580261406) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 698139315498287116) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1130538762373087342) (lf 761931) (lf 761931)) (node (lf 135805928259798) (lf 8781713156148537688168) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 125905692598437) (lf 1572928) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389107741) (lf 1062934734143586324) (lf 8389107741) (lf 8389107741)) (node (lf 12986944727638820388896) (lf 738671705970737172) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3514795))) (node (node (node (lf 1188972292462395396) (lf 3359035) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416781) (lf 8855220874082240544808) (lf 59926672416781) (lf 59926672416781)) (node (lf 614411) (lf 101165472088112) (lf 614411) (lf 614411)) (node (lf 15772246187) (lf 140753461166112) (lf 15772246187) (lf 15772246187))) (node (node (lf 1147016) (lf 3309923) (lf 1147016) (lf 1147016)) (node (lf 16308920467) (lf 8855446078252865290324) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1062958374113345606) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 1044936275599491120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286299) (lf 112161460944936) (lf 1286299) (lf 1286299)) (node (lf 35737953558569) (lf 1062934733606715404) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826971) (lf 747672308155727880) (lf 1826971) (lf 1826971)) (lf 1693418338862825528)) (node (node (lf 100617059377319) (lf 138554572243056) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309023) (lf 1062934734277804054) (lf 4228309023) (lf 4228309023)) (node (lf 1990887) (lf 1107967979624464406) (lf 1990887) (lf 1990887)) (lf 3244301))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 90117) (lf 90117)) (node (lf 127004935774343) (lf 7822131141761518780444) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292335) (lf 10402267168) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 1153040261929697302) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520455) (lf 3522875) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238059478307651596) (lf 8265006128515753967656) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 138001997414448) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 7305658340891777351716) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3422740499) (lf 3260777) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 1130537660177088582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541484) (lf 135247849717808) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 18143888187405) (lf 138549740404776) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543145) (lf 1130538755796418572) (lf 4362543145) (lf 4362543145)) (node (lf 1663131) (lf 9076861008551869251592) (lf 1663131) (lf 1663131)) (lf 1024123))) (node (node (node (lf 4630585349) (lf 3490079) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 7822284264148849655836) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231151800) (lf 17181138976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1071947978161569824) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932933) (lf 3211591) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189349391) (lf 95669054717996) (lf 26941189349391) (lf 26941189349391)) (node (lf 990904631520952460) (lf 17181138992) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823917) (lf 7305739405685070168100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981046450943836164) (lf 3424633) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702591025317) (lf 738675560167014408) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1130531064315183192) (lf 122610110881991) (lf 122610110881991)) (node (lf 64329148440629) (lf 1107986671322398776) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 18144022421519) (lf 116559910174766) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558540946620442) (lf 137998239399950) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 78068547059726) (lf 15101304989) (lf 15101304989)) (lf 139104664527037))) (node (node (node (lf 7231862348606289805445) (lf 3375405) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 138548935098396) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747289221) (lf 1071946881670430756) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257863) (lf 107757508788256) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758734477) (lf 3260753) (lf 13758734477) (lf 13758734477)) (node (lf 855780147877691534) (lf 138550143057966) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756684) (lf 1130537659237564472) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584210991) (lf 1062939679261327396) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 95667980976156) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 1130531058946473992) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1071986464089030764) (lf 53332287348821) (lf 53332287348821)) (node (lf 1103514964915290292) (lf 1071984262045827152) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1297071879269629980) (lf 116560447045686) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 9224227824150015983770) (lf 828747553519894548) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 9002749776382260445198) (lf 14967038111) (lf 14967038111)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3391797) (lf 10134610055) (lf 10134610055)) (node (lf 3154468875) (lf 105563719991326) (lf 3154468875) (lf 3154468875)) (node (lf 15638143173) (lf 1130531060959739942) (lf 15638143173) (lf 15638143173)) (node (lf 15638241449) (lf 1071975465952673824) (lf 15638241449) (lf 15638241449))) (node (node (lf 11745222791) (lf 3539291) (lf 11745222791) (lf 11745222791)) (node (lf 11216124826914795126824) (lf 9298239982621621616704) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48933972254741) (lf 1098986071620747332) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 1044926379994775590) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819742003734659206) (lf 112160789856286) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 137998104920076) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007691) (lf 747672307484590088) (lf 1007691) (lf 1007691)) (node (lf 1112522164304265398) (lf 9076897092324469669996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026919682631073957) (lf 1671244) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12685058221) (lf 1130537656821645332) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 9076861015148939018260) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260681)))) (node (node (node (node (lf 1161938600137375748) (lf 3162391) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 819750800968704134) (lf 7822176177757792567324) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1581121) (lf 10402529312) (lf 1581121) (lf 1581121)) (node (lf 7315693637) (lf 747687700647411744) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 3440961) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 8265060171711282511912) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 138003205521456) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 1153012775078117412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161191059) (lf 3309933) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 138554572243056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 140754334302278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 1071984262045827120) (lf 7986913395) (lf 7986913395))) (node (node (lf 85837127537679366701088780) (lf 100067101294636) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 106115288719529) (lf 1130493675953225742) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 1107962482066194444) (lf 6510321741) (lf 6510321741)) (lf 2056435))) (node (node (node (lf 2483200005) (lf 3277089) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 105563585773596) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441906360) (lf 137999715532836) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 118753161773088) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 8855355984270085161004) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436432455) (lf 891813891691561016) (lf 5436432455) (lf 5436432455)) (node (lf 139104127590605) (lf 882795692287361060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 137997836484616) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 1130534362850115672) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 9076770962947600744504) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572064459407374) (lf 138550143057966) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 1062934733740933134) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 1107963581577822222) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212))) (node (node (node (lf 2617319431) (lf 3506477) (lf 2617319431) (lf 2617319431)) (node (lf 101716168319113) (lf 7527028273677414498334) (lf 101716168319113) (lf 101716168319113)) (node (lf 5839052807) (lf 91269867372582) (lf 5839052807) (lf 5839052807)) (node (lf 16040911015) (lf 108857020432416) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3490133) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 891820488761327684) (lf 5704933395) (lf 5704933395)) (node (lf 132507192058031) (lf 140748494864420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371463) (lf 112160655638556) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 1130534357481406472) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054346977364) (lf 1108015258624950299) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 7986896951) (lf 1108016358136594512) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 1490998) (lf 1351717) (lf 1351717)) (node (lf 4362575901) (lf 891797948303196180) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 140747018207246) (lf 53332555800657) (lf 53332555800657)) (lf 3260675))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 8855401012569777553438) (lf 11745452171) (lf 11745452171)) (node (lf 127557845958852) (lf 1130534359494672422) (lf 127557845958852) (lf 127557845958852)) (node (lf 7449976939) (lf 1071984262045827104) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 3440993) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3691421747) (lf 8855392030659290234956) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 140750642962500) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 8560262118987189125158) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386419851398) (lf 131951999451166) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 1130511268005314572) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1044909887320227848) (lf 1810643) (lf 1810643)) (lf 7986815065)) (node (node (lf 1368103) (lf 1736788) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 882790749182656534) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 972859988789952534) (lf 843877) (lf 843877)) (lf 3391755)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 1035927981531652230) (lf 6420241642551826022428) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11806208975238779568176) (lf 138004279394336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 90165322481696) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 846771849111306380) (lf 8855392010868080934952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 138004547862576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 90165322580004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 1130480481410842632) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 129752774836304) (lf 52232775721031) (lf 52232775721031)) (node (lf 16443662515) (lf 1071986461069115440) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 117659287601196) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565532897448) (lf 137998239137806) (lf 105565532897448) (lf 105565532897448)) (node (lf 8389369941) (lf 972854491231944716) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347516))) (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 8855392004271011168284) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459212463857246212) (lf 1130512369127571492) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 7986864231) (lf 135247849455648) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472331) (lf 3539277) (lf 13758472331) (lf 13758472331)) (node (lf 91276186993368266130636814) (lf 9298122878036193493036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 972878684984377400) (lf 7449747471) (lf 7449747471)) (node (lf 9298240007368016167084) (lf 8560181053094384680996) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136348821) (lf 3441021) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1130511267736879112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 9076897063737167347768) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999886538786652302) (lf 112162266251316) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564827) (lf 1130537656418992142) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 6789140487533087719438) (lf 6510338135) (lf 6510338135)) (lf 141304224555201))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 828755251310133384) (lf 8855211861385427648542) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503777927) (lf 1130511269750145062) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 118753162035232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239499) (lf 3490135) (lf 3154239499) (lf 3154239499)) (node (lf 35737416622121) (lf 138550679928886) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 972885282054144068) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268718) (lf 9002983975657512042532) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 10256777044238822162438) (lf 131951865233436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802102669491) (lf 1130538755527983112) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272277) (lf 1099009161364930670) (lf 15101272277) (lf 15101272277)) (node (lf 65428660084791) (lf 9076897081329353392216) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10773348927599102173188) (lf 123158187999296) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8389107765) (lf 1130522263658627092) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517664) (lf 1153052356020912142) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3350935))) (node (node (node (lf 1188972292462395396) (lf 3211577) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055131685) (lf 138549069316126) (lf 26941055131685) (lf 26941055131685)) (node (lf 127557845958792) (lf 1130538757541249062) (lf 127557845958792) (lf 127557845958792)) (node (lf 15906726091) (lf 1108015258624950304) (lf 15906726091) (lf 15906726091))) (node (node (lf 9530605704) (lf 3539297) (lf 9530605704) (lf 9530605704)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 1130522267014070342) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488510795824) (lf 9076870032243798425638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253979) (lf 98967321215016) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 972862741059141644) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 738665111048454152) (lf 1827027) (lf 1827027)) (lf 7852597305)) (node (node (lf 10847144907794660253702) (lf 1753174) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362592303) (lf 85222218137622) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 7305649325995941199894) (lf 1925349) (lf 1925349)) (lf 3522827)))) (node (node (node (node (lf 1089541) (lf 3359007) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 9297942725255005323292) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806208974138999439392) (lf 135247849324571) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15638241445) (lf 91262686642208) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 8855446054063609479208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886871693) (lf 134148203610139) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 1071946878650023972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004465157) (lf 3391859) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 1130484879457419272) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 138005084799056) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566579) (lf 1108016358136594480) (lf 8389566579) (lf 8389566579))) (node (node (lf 990895282651873428) (lf 98967723868206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499739) (lf 1130511268139532302) (lf 499739) (lf 499739)) (node (lf 8389369885) (lf 6051198666989325418510) (lf 8389369885) (lf 8389369885)) (lf 141304224719085))) (node (node (node (lf 13221601413) (lf 3227943) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 9298167905236374257692) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758931077) (lf 137999715794980) (lf 13758931077) (lf 13758931077)) (node (lf 7986798631) (lf 1044936275599491104) (lf 7986798631) (lf 7986798631))) (node (node (lf 11610988677) (lf 3539279) (lf 11610988677) (lf 11610988677)) (node (lf 105015105872015) (lf 138550008840236) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 1062950677531951160) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007367613317292) (lf 9076689887159191650340) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248530) (lf 3383707) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 31339772698647) (lf 137997836746760) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1130537662458789992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 9076861042636729712710) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 35736342749213) (lf 138550545711156) (lf 35736342749213) (lf 35736342749213)) (node (lf 2056371) (lf 747682760227078164) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 7969732108252646506510) (lf 6376054815) (lf 6376054815)) (lf 141304157438144))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962468488) (lf 7084369466302363254814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13356277897) (lf 137999850012710) (lf 13356277897) (lf 13356277897)) (node (lf 16175145191) (lf 135247849717792) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961448981879698046982) (lf 3359067) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 9298113881832055013440) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 1062957274601717828) (lf 1744981) (lf 1744981)) (node (lf 62129856946281) (lf 9076870031144286797860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 94568603549726) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 1130484879725854732) (lf 135802102669479) (lf 135802102669479)) (node (lf 778323) (lf 140753461534830) (lf 778323) (lf 778323)) (node (lf 135805928259766) (lf 9076861061328427384936) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99517413499013) (lf 116561923440716) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559221) (lf 1130533258775068692) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 7305649324896429572116) (lf 141302345490649) (lf 141302345490649)) (lf 3547567))) (node (node (node (lf 145138219294726) (lf 3391803) (lf 145138219294726) (lf 145138219294726)) (node (lf 59926403915789) (lf 98967321215016) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 138001057775664) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1108019656671526944) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 1089971177462849682) (lf 9298167936022699835476) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771093) (lf 1130533262130511942) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1107986671322202160) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302683) (lf 116559507521576) (lf 1302683) (lf 1302683)) (node (lf 4362543159) (lf 1130533258238197772) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 1153012773199069192) (lf 1728715) (lf 1728715)) (lf 1693418338862694456)) (node (node (lf 96218610196615) (lf 1966192) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228243487) (lf 1071941933532561430) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9076626829067826954262) (lf 1990891) (lf 1990891)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 100617059360903) (lf 7895918118056491204636) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819292319) (lf 138001863180320) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 9076861016248450646038) (lf 7047258181) (lf 7047258181))) (node (node (lf 11342520453) (lf 3350935) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238059478307602444) (lf 9298023796645367906344) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710789) (lf 10402529328) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930564993069) (lf 747687703466000420) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 82814444134824463330082835) (lf 3309929) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 123159664394326) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 1107994370387132486) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663541480) (lf 1044953867785797680) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 51129505521685) (lf 1376296) (lf 51129505521685) (lf 51129505521685)) (node (lf 11511056563710617616424) (lf 140754333827084) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9224371956932425629850) (lf 882782497342226444) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1007731))) (node (node (node (lf 1409392645) (lf 3178785) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 7896071240443822080028) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 17181925408) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 1107976775717404704) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 3227975) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 100067101294636) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062962225558880396) (lf 17181925424) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091597) (lf 828752496758816804) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981059645083369476) (lf 3449251) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025301) (lf 747682759421771784) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 1062968269717995608) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566549) (lf 140749837041720) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664234464075638292494) (lf 117659421818926) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564861) (lf 1130522263255973902) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 78070694543374) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 101716168335497) (lf 6420223629252828135454) (lf 101716168335497) (lf 101716168335497)) (node (lf 1026937276964839556) (lf 1098968479434702884) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 1062957271447273504) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 3342675) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 100067638165556) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1130538758749208632) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 1071946878650286116) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650327059) (lf 98966515908636) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 1062934733338279944) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 1130534364192292972) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 1071986461069115472) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1297089471455674396) (lf 117659958689846) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1548349) (lf 1130504671472320532) (lf 1548349) (lf 1548349)) (node (lf 123160269340830) (lf 9076536752677232869390) (lf 123160269340830) (lf 123160269340830)) (lf 3187075))) (node (node (node (lf 11208351879) (lf 3424565) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 8265060166213724373022) (lf 11745468587) (lf 11745468587)) (node (lf 14564237449) (lf 1062940781927301158) (lf 14564237449) (lf 14564237449)) (node (lf 16175145129) (lf 1098997064119549984) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745353871) (lf 3318163) (lf 11745353871) (lf 11745353871)) (node (lf 11216124835161333678120) (lf 131954281152576) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 64327403610133) (lf 1130537660042870852) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856716849) (lf 1107976775717486630) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963857191810515078) (lf 116558836432926) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135801968320663) (lf 828747552983023628) (lf 135801968320663) (lf 135801968320663)) (node (lf 614427) (lf 74770012176392) (lf 614427) (lf 614427)) (node (lf 7986913385) (lf 1153056760375722092) (lf 7986913385) (lf 7986913385))) (node (node (lf 1026915284316102788) (lf 117661971955796) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12685058205) (lf 1130538756333289492) (lf 12685058205) (lf 12685058205)) (node (lf 140752589668572) (lf 1153055654958497812) (lf 140752589668572) (lf 140752589668572)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 1035927981531660455) (lf 8264898035527627112476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 35738221944865) (lf 16844980256) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693605) (lf 90163174998048) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 3473729) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 8855355982071061905448) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 127553751547952) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 828752495148138532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 10402881584) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002018649834291348) (lf 138003205521488) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395719213236274) (lf 1099005860212703280) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 85837127663781805736280084) (lf 105564659515436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703145) (lf 747682759824424974) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 738667307924226060) (lf 8389402717) (lf 8389402717)) (lf 2056427))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 8855355975473992138780) (lf 57727649128485) (lf 57727649128485)) (node (lf 1613893) (lf 828752501791981604) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 127550328537120) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797121271134789636) (lf 3391821) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 6376005703) (lf 1130512370469748792) (lf 6376005703) (lf 6376005703)) (node (lf 139104127590573) (lf 7969876235535350530084) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 828747552714588168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 1130537661385048152) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329169461) (lf 9003056044246666379320) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014031999119) (lf 1425454) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056381) (lf 1130533258372415502) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 140747018076174) (lf 14832738461) (lf 14832738461)) (lf 9335178535360133824700))) (node (node (node (lf 4764803079) (lf 3522861) (lf 4764803079) (lf 4764803079)) (node (lf 128105521160357) (lf 8264898036627138740254) (lf 128105521160357) (lf 128105521160357)) (node (lf 1468229559387742214) (lf 137999849750566) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 972886377069330464) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3539285) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 131953475846196) (lf 26941189365801) (lf 26941189365801)) (node (lf 12470512451469814947858) (lf 1130512371275055172) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 131957436268774) (lf 8560262117887677497380) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 47832447049751) (lf 116558702215196) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 1098963530357309448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509781) (lf 1108015261108060268) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986798679) (lf 9003056061838852423768) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078370853) (lf 112163071557696) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389140541) (lf 1130512368053829652) (lf 8389140541) (lf 8389140541)) (node (lf 53332555735073) (lf 8560262105793049591822) (lf 53332555735073) (lf 53332555735073)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 117658348077086) (lf 15772016811) (lf 15772016811)) (node (lf 118760544960648) (lf 1098969578946330662) (lf 118760544960648) (lf 118760544960648)) (node (lf 7315742795) (lf 1099005860212703264) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722761) (lf 3473761) (lf 9597722761) (lf 9597722761)) (node (lf 11289920813158069854226) (lf 9298113888429124780108) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 102762974726248130400632900) (lf 140754334285892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 1153040263003439142) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 891797947766325260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 1107960283042938888) (lf 1810635) (lf 1810635)) (lf 7986815033)) (node (node (lf 30239724216359) (lf 123159664394326) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091037) (lf 1130511268676403222) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1107967979624333334) (lf 876647) (lf 876647)) (lf 3440907)))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 8855211860285916020764) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568160) (lf 130852286480416) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 1044925280483049504) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674276) (lf 9298113868637915480104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 130852286480432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091627) (lf 972867685371478052) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 698136016694919176) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 138004547862608) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 1108015258624950320) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 131952938975276) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532881064) (lf 828747553117241358) (lf 105565532881064) (lf 105565532881064)) (node (lf 6241820701) (lf 8707836057283482812428) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675216444))) (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 9298113862040845713436) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459221259950268420) (lf 90165322481691) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7449927751) (lf 17180262432) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 3359055) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449665551) (lf 1130522266074546232) (lf 7449665551) (lf 7449665551)) (node (lf 8855504637150434525356) (lf 8707755005684329529380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 3473789) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 891797947497889800) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1071984265065775208) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 1153056756886061112) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 999903581552459926) (lf 116560312827956) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056383) (lf 1130538755930636302) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 7231862345302922264590) (lf 794719) (lf 794719)) (lf 141303419248833))) (node (node (node (lf 2617434119) (lf 3506479) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962468516) (lf 94568603549726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 126458200121478) (lf 891803996086911014) (lf 126458200121478) (lf 126458200121478)) (node (lf 1908841) (lf 127550328799264) (lf 1908841) (lf 1908841))) (node (node (lf 25840603750407) (lf 3178841) (lf 25840603750407) (lf 25840603750407)) (node (lf 62125695688745) (lf 8855355995265201438784) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 1130522266879852612) (lf 14430134419) (lf 14430134419)) (node (lf 131957436235950) (lf 8781695104366632828964) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 140747891343368) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687700) (lf 1130537662861443182) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 1153055659521900632) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413531813) (lf 131954281152576) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094009373) (lf 1044920335634071572) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600452128) (lf 1107966880112705556) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3449251))) (node (node (node (lf 145136138895364) (lf 3277113) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055082509) (lf 6715398561528040243240) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557845942408) (lf 140748629696550) (lf 127557845942408) (lf 127557845942408)) (node (lf 15906726059) (lf 140753326932000) (lf 15906726059) (lf 15906726059))) (node (node (lf 1163404) (lf 3162467) (lf 1163404) (lf 1163404)) (node (lf 12282388627) (lf 8855401042256591503444) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1044943975603830854) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488242360368) (lf 1153052357631524902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 221203) (lf 100066832859176) (lf 221203) (lf 221203)) (node (lf 35737953558581) (lf 1130522263121756172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 8781388844198808289288) (lf 1827019) (lf 1827019)) (lf 7852466233)) (node (node (lf 10847144912192706764806) (lf 131956428636256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592287) (lf 1044920335768289302) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 738672807629848598) (lf 1990885) (lf 1990885)) (lf 3178765)))) (node (node (node (node (lf 872488965) (lf 3408159) (lf 872488965) (lf 872488965)) (node (lf 31339370061863) (lf 9297969746852769595420) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197744825) (lf 135250333057056) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 91264834125856) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 1062952877763625100) (lf 123156577386536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629957) (lf 134150821412912) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1098968476816900132) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 46731190509573) (lf 3424627) (lf 46731190509573) (lf 46731190509573)) (node (lf 103916265447573) (lf 698140414741495816) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 135250333057104) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852679253) (lf 140753461166128) (lf 7852679253) (lf 7852679253))) (node (node (lf 990895282651873420) (lf 100067235512366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516147) (lf 891797947900542990) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 6051207674188580175886) (lf 15101305045) (lf 15101305045)) (lf 141304224719069))) (node (node (node (lf 11074183301) (lf 3309863) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826474012186542088) (lf 123155772080156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15369674949) (lf 972867689868099620) (lf 15369674949) (lf 15369674949)) (node (lf 6912794663) (lf 1098979471933243424) (lf 6912794663) (lf 6912794663))) (node (node (lf 13758472325) (lf 3178833) (lf 13758472325) (lf 13758472325)) (node (lf 131404458746023) (lf 105564793733166) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965261) (lf 1130533261190987832) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1153030367264423972) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 86871887822876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 972862740790706184) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061472918) (lf 1108013062084804712) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980628) (lf 9076870049835984470086) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 53328528793629) (lf 1474612) (lf 53328528793629) (lf 53328528793629)) (node (lf 1400987) (lf 1130494775867523092) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 8560027918612425900046) (lf 778271) (lf 778271)) (lf 1157563658807279808))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962452104) (lf 100066161770526) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638143175) (lf 972868789379727398) (lf 15638143175) (lf 15638143175)) (node (lf 132506789404841) (lf 17180524576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3440987) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734814781461) (lf 1130533261996294212) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 828753594659766310) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532423) (lf 95668115193886) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 738675560435449868) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 140754334629998) (lf 778315) (lf 778315)) (node (lf 135805928128694) (lf 9076870068527682142312) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 125906229502117) (lf 117661435084876) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559213) (lf 1071941933398343700) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 738671708118220820) (lf 141302345474265) (lf 141302345474265)) (lf 3178761))) (node (node (node (lf 145138219294724) (lf 3440955) (lf 145138219294724) (lf 145138219294724)) (node (lf 90671650296583557193433100) (lf 7084369471799921393704) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 107762541953072) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 140753863868448) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1071965573368102982) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363561) (lf 127550328799280) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1269907) (lf 117659019165736) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 1130534357749841932) (lf 3825655849) (lf 3825655849)) (node (lf 2056403) (lf 1044909887320358920) (lf 2056403) (lf 2056403)) (lf 13872483031964266987576)) (node (node (lf 127005338443943) (lf 2064508) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575607) (lf 1130537656955863062) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 9076680872263355498518) (lf 133056612319460) (lf 133056612319460)) (lf 3244303))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 9297870667660967264284) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819226783) (lf 108862053597216) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 9076870023447705403414) (lf 7047258149) (lf 7047258149))) (node (node (lf 1122437) (lf 3375425) (lf 1122437) (lf 1122437)) (node (lf 95119232770189) (lf 7822338313941447966760) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 16844980272) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129722662957) (lf 7969741127546529169444) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 131955757547606) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 1130538759688732742) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140753663525096) (lf 1062968266563715120) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 33537319477261) (lf 95669054717996) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115288719541) (lf 698139315632504846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 76971182915596) (lf 1810525) (lf 1810525)) (lf 1007723))) (node (node (node (lf 2483134469) (lf 3211553) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 8855301932278463594524) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441922748) (lf 747687708499165220) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 140748628738080) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 3260743) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 7896071249239915102252) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 882806692436803640) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091565) (lf 9002839860469435924516) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645553156100) (lf 3539321) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 134702859460773) (lf 1130494775062216712) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 1130533263338471512) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566517) (lf 8560262128882793775160) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 123156980039726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548467) (lf 1044920335231418382) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 972855590743441422) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131196))) (node (node (node (lf 1006706695) (lf 3440941) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160359) (lf 6715371534432717832222) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 1107975678689460260) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1107993268392067104) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 8265096207105371308084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 140749837656120) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143666995246) (lf 1098968476817162276) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371475) (lf 100066027552796) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 1130533257969762312) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 1099008061853302892) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1099008059235991632) (lf 2023543) (lf 2023543))) (node (node (lf 1297089473536073758) (lf 131953610063926) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362575925) (lf 882790749048438804) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1153011674090078222) (lf 1843297) (lf 1843297)) (lf 3195139))) (node (node (node (lf 13355835527) (lf 3473717) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 9298113863140357341214) (lf 11611234443) (lf 11611234443)) (node (lf 15637979273) (lf 1130533259983028262) (lf 15637979273) (lf 15637979273)) (node (lf 1080992019110461608) (lf 1108004263508508704) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 96217938911371) (lf 3375457) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161333661736) (lf 138551351017536) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 51132995510293) (lf 1107993270875504708) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695761) (lf 140748628820006) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386419851410) (lf 117658348077086) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7010591510958326464662) (lf 1130504670935449612) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 74772159660040) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 7986913369)) (node (node (lf 1026919682362613892) (lf 131955623329876) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 16980091061) (lf 738675561106538518) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668568) (lf 891795194289324054) (lf 140752589668568) (lf 140752589668568)) (lf 3326217)))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 8855193845887406506012) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35737953509409) (lf 138003205521440) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564549) (lf 828752495148040224) (lf 7852564549) (lf 7852564549))) (node (node (lf 80396297311661228071944203) (lf 3506497) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304812884133) (lf 9298077839840896450600) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 138004279394352) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 882795691481890852) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 129752774959212) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 127553751547984) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 1108013059601662000) (lf 16577896691) (lf 16577896691))) (node (node (lf 85837127663781805736280076) (lf 112161729380396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105565532897460) (lf 1130494775464869902) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321693) (lf 738667310071709708) (lf 6510321693) (lf 6510321693)) (lf 2072701))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 9298077833243826683932) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 882795697320525860) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 129749620228128) (lf 7047274567) (lf 7047274567))) (node (node (lf 10537246859) (lf 3457357) (lf 10537246859) (lf 10537246859)) (node (lf 34637770711055) (lf 8855392013067104190508) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747527) (lf 101165472284728) (lf 7449747527) (lf 7449747527)) (node (lf 139104127393965) (lf 891802891542118436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626117) (lf 3391869) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1130504670667014152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 1130538760896692312) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664576213) (lf 9076843020541638803512) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122606218043535) (lf 100067638165556) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564851) (lf 1071941932995690510) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 6125057700878335901710) (lf 16980353181) (lf 16980353181)) (lf 141304224686305))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 1130504672680280102) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1107994367903711264) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3359063) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 107762542051396) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 8707836070477622345764) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10256632915856606773254) (lf 117658213859356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957927) (lf 1130537656016338952) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384981) (lf 1108015258960576620) (lf 14564384981) (lf 14564384981)) (node (lf 7986798647) (lf 9076843038133824847960) (lf 7986798647) (lf 7986798647))) (node (node (lf 10773132750418941878276) (lf 116561118134336) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4094074925) (lf 85222083919892) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 9076770939857856561166) (lf 53332287299617) (lf 53332287299617)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053937981860438154) (lf 123155906297886) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127556637982856) (lf 1130537658029604902) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 1108013059601661984) (lf 7315742763) (lf 7315742763))) (node (node (lf 9530605704) (lf 3490145) (lf 9530605704) (lf 9530605704)) (node (lf 12282405043) (lf 116561923440716) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 108862053679174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992464) (lf 1153049059096592422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 1294366) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1130512367516958732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 140746615422984) (lf 2056413) (lf 2056413)) (lf 7986683961)) (node (node (lf 10846928735012546469894) (lf 131955757547606) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564735) (lf 891797948437413910) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 140747554947094) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457291)))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 9297933718055750565916) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208975238779502624) (lf 134150821412896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443580645) (lf 1107975676205760544) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 1062944631225090188) (lf 8855401018067335692328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 130850138996784) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1044925280483147812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 29139004465171) (lf 3482023) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 1130481580922486792) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 130852286480464) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 140753326932016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 138550008840236) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516157) (lf 1130504671069667342) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 9076861010750892507148) (lf 8389369933) (lf 8389369933)) (lf 14020088513050138345532))) (node (node (node (lf 10000375941) (lf 3162407) (lf 10000375941) (lf 10000375941)) (node (lf 57728186064937) (lf 116558702215196) (lf 57728186064937) (lf 57728186064937)) (node (lf 1459221260487139332) (lf 90170356006948) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7449927719) (lf 101160438923296) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093899) (lf 3408207) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879407054918) (lf 1044936279022436408) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9298240007368015970476) (lf 8781541981979301953572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 810733704834072708) (lf 3506557) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772796967) (lf 1130512367248523272) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1130534363923857512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 9076861041537218084932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 999903581552459918) (lf 117659824472116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466539) (lf 85222083526676) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 7305649321597894688782) (lf 6510338079) (lf 6510338079)) (lf 141304157569248))) (node (node (node (lf 4764917767) (lf 3522863) (lf 4764917767) (lf 4764917767)) (node (lf 1044928033423917192) (lf 8855220868584682405918) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14564253893) (lf 1130512369261789222) (lf 14564253893) (lf 14564253893)) (node (lf 7584161833) (lf 129749620490272) (lf 7584161833) (lf 7584161833))) (node (node (lf 2080497671) (lf 3211609) (lf 2080497671) (lf 2080497671)) (node (lf 62126769446959) (lf 112163071557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309182611) (lf 1044942876092203076) (lf 16309182611) (lf 16309182611)) (node (lf 131407344877742) (lf 1153049058962374692) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171532435) (lf 1277980) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802505339063) (lf 140754333794312) (lf 135802505339063) (lf 135802505339063)) (node (lf 778333) (lf 1108016360619688046) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 1153056759033544792) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95119098552453) (lf 138551351017536) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107757) (lf 1130531059751780372) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738332016672) (lf 140747420729364) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 3309881) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 7895990182247599030312) (lf 59926672416805) (lf 59926672416805)) (node (lf 630859) (lf 140754334040102) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 1108016358136594464) (lf 16040943819) (lf 16040943819))) (node (node (lf 1163400) (lf 3195235) (lf 1163400) (lf 1163400)) (node (lf 16308953267) (lf 9298122900026426048596) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130531063107223622) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312604388730732592) (lf 972878680487821360) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 221195) (lf 105564391079976) (lf 221195) (lf 221195)) (node (lf 3825655861) (lf 1130531059214909452) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1153011673687425032) (lf 2056415) (lf 2056415)) (lf 7047159865)) (node (node (lf 10847144912193109417990) (lf 1835104) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4228309039) (lf 1130531059885998102) (lf 4228309039) (lf 4228309039)) (node (lf 1925351) (lf 9076536757075279380502) (lf 1925351) (lf 1925351)) (lf 3195149)))) (node (node (node (node (lf 1409359877) (lf 3440927) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 98966515908636) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197728441) (lf 135248185573408) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 972868784883023904) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888523) (lf 3342661) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 138005084799024) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 1107975676205858852) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859493557) (lf 1130485978969063432) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 138005219033168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679221) (lf 972878680488017976) (lf 7852679221) (lf 7852679221))) (node (node (lf 8117414155484147122316) (lf 105564793733166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516139) (lf 1130512367651176462) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 738668406630514702) (lf 15101305037) (lf 15101305037)) (lf 141304224719037))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 9298239962830412316700) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295801989) (lf 1044925283906158628) (lf 14295801989) (lf 14295801989)) (node (lf 16040927463) (lf 1107986671322202144) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3211601) (lf 11611119757) (lf 11611119757)) (node (lf 131403384938639) (lf 8855355985369596788782) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096337) (lf 1071957876786708536) (lf 7584096337) (lf 7584096337)) (node (lf 7584211051) (lf 972867685371740196) (lf 7584211051) (lf 7584211051))) (node (node (lf 7822230220957683957892) (lf 92369446043676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508503) (lf 1130522262853320712) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798001593970114710) (lf 1130538761970434152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 140751984590928) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 53330676293663) (lf 105565330604086) (lf 53330676293663) (lf 53330676293663)) (node (lf 2056363) (lf 85222083657748) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 8707601871202370748430) (lf 15101321431) (lf 15101321431)) (lf 141303352131776))) (node (node (node (lf 11208302727) (lf 3326257) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 7896071241543333707806) (lf 1400875) (lf 1400875)) (node (lf 14564253833) (lf 1130522264866586662) (lf 14564253833) (lf 14564253833)) (node (lf 15638257833) (lf 1044953867785797664) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745222795) (lf 3473755) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446953) (lf 8855401031261475225664) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135158293) (lf 1071964473856475204) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946225) (lf 91264834207782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (node (lf 100617327796375) (lf 1130494775330652172) (lf 100617327796375) (lf 100617327796375)) (node (lf 778267) (lf 1130538762775740532) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 9076897090125446414440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692565637) (lf 131955086458956) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559197) (lf 1130534358286712852) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942040) (lf 1098959680723877908) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211529))) (node (node (node (lf 11342520455) (lf 3473723) (lf 11342520455) (lf 11342520455)) (node (lf 90673421238059478307651620) (lf 8855256902879259574312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128656552321162) (lf 138001863180336) (lf 128656552321162) (lf 128656552321162)) (node (lf 62129722712141) (lf 140753998102560) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 3422724115) (lf 3211625) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 9298239993616737894484) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 1130534361642156102) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419347177) (lf 129749620490288) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269899) (lf 123156577386536) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 1098963530625744908) (lf 4362543157) (lf 4362543157)) (node (lf 1728667) (lf 140746615554056) (lf 1728667) (lf 1728667)) (lf 1693418338057388088)) (node (node (lf 100616656707719) (lf 6198817663272125448220) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575599) (lf 90170355646496) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8560262110191096102934) (lf 1876069) (lf 1876069)) (lf 3490067))))))
set_option maxRecDepth 524288 in
private def p35802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1540fa50d5921a2032869c59d1fbf16fc2f0416b80da3f7a0b3c16b002a059a868c03903c1433e1fa85b720851d1608381368e8316742a985e08d771d142fa87408d6f1aec2f986b6a19b16843d785e4a19724d4424c917109143263dc85e6909b224c42650c784c20ad2862c62703d1430e1b2835d04a913ce2798584925f0ad4497893110a1430633886cea17f1c3c39f50bd8b421ee285dc405080e084a85cc40306cd42de0838164a16b187c24f86baa167221448350b18e1e3ed2857c107027942b60998330a157041c854c0910031429e3c487baa14b3efc3a14f018e1e1d0a3aec75d0bf21d8277eceff1e021b6c77e50a38d5e1eda7cfc17b1f3e161284ec12b2139428632782128bd30ffc7fc45e78bd215a42f348838746224c441486d924a21b284fc751139542762d4819a833b05e40ce509b8b82178277dc313026d3bde77b8efaa133099c00c5097a0de01ea84ac63f0d99424e19e81f4a1230ffc210508f853e1b42799cf330ee61dc47954f339e661ddc7a9508d8c921b32845c0590899422617783c29e4f1da43b38f26a10f192c2fe47cf907a1f3c454844ca10b0d1c039908383ea420636a87dca0ff0914325805f041d41f614f86d2a0f701dc417c82f20f324ac3ef485b923e216a83bc65903e641d636a88fca0e724a442c506da0c641b403b507180ee41be450906d92521f72835cc9f0eca3282834cd1b20cf1d9468f506584ca0b0a464c92511913df63c18f7c8e2b17f43c587150b09418e41b88a103ea1d4422650618c7e199a82fc5530f81417625f897ea0b70fcc209505587961052491c9330ef61f563ea89229c2b16343c84e0d92522282705ce0d1c16388410b8e149c1708b41108e0a9c1b3834716821b1c351e4e3c187928f231e0c3c84f839f061bec30e879b0f6e3efc82a47118f161c4282ac5530e793e0e37d861d0f361acc35887b90f6e0f742cf90550bc20a2c2bb85790da63efc7c18fb10e7e0c541e150598c0a10d24a6c1831299415e13283c2a0ab1ee41ee86d31f7e3e0c7d882650e7e0c8c14947118e221612829c2ff0c0e00ac0e950518e721ea2827c1070271410e82185d2a09b169421c84a2a09705cc1fd80d90351409e1f99026a0931cd439785fca08f0f5c3488796a08b1754821c417208323bc478888e836b05ec0da503f8b2e1a247be47ab8b561eaa0a0c7890f521eac387861d0bf904ee09d8011028110ae01a86250646092c0f3442988560e94214503d8fbe1f2600587c90f8d40ee33b847ea07301ac299864d08a940c629990309df73c1477c876f1e1d3bde77d8ef70eda3c2277dc7770ed63bea81bc359048e084281ac60703a140ce27d8554900f1f3c403503186ca4042817c64d205b1c3c1ae875ea0570bdc1e1502985de0da2813c3cd082d409644b8436a047041c0b45021921a21d280fc0410031407618b83270785406e30f849d088940661328292a02f24ac4014baf97622ebc2c2501591ca2272809c92b105d4046387875ea01f0bf41c7500d82120f0a41ac03d065604f23e9c7d3106920263e98808813705fc04d48d9921a23627ffc6490ca20b1240dcfff1035402e3eb8820a01319c43665007916a24b2802c64f0421400e0868162a003041c0b14fff9276239a7fec131025600627fdc5fb0e7d3fe613282c89fef16942824ff59fba17527f9c65108a93f5e0bc8fd69fe319441094fef87be109a7f6c8990ff3247c3fc4feb87c2109a7f4c80502493f9e0bc8fd4916b24ec45a4fe5921a2012484c91f121121a6387873c8fb71f6c4344fe38f121eaa7f0c92b112d3f7e3288210919f24ec46748b9902223a23ebc7d71171211649888449fbb3dec4744fdb919e24ec4964fd98faa2342469c8d311e221ba7e5c1791f953f5e2d68fd587be06727e9c89d11ca20ca7e8c3dd1f5d235e44b892b11ad205e2d688169f9f219449288129f9716bc7e54fcd912e24ac47f4fcb87da06727e4c72707a61e527e3c657039a3a5a7e2c6710d653f0e432892512653f0632386cc9cdb09941624e659cca1dc43b98e389ccb38ec3ba8e5e9c7b38f473287771cd9383e0e68e0e9f7f17e42fd86cc9f7b17c42f986cc9f770ba41844fb98fb224da7dbc09d0cfa3eba7dac6470eb524563eb89149f270f547c94fb39ef63ea27d8c3dd08413ea61e88fa89f5f099414c4fad8f120fac35787ac9f57195c37a48f58f0623d27d4c7830b361c9c3ca4fa79f1210527d2c889102324c44084fa39f12104a7d0c1d507c60a4a7cfc10f0369218e49888629f3b1c3c3a04f9b8a8a131c2774f99898e147a7cbc3111f1d3e5608a87190a0d3e4e2cd868b0f2d3e461778f8f84ca0f8c1e14f8d82e2166c0c64f8b8f060dfc39384130f263e267bd88889f0f06740cc83e502793e16175834891eb166c3ca482d905a1b5649488368da71b4c2fb86d491231f6c44848578fb6215a3e2c7c511ea17ba429c91710a53e0e1ff87b8909f24ec4274f81820e00627bfc17b036d3df6379879712263dee498892e9ef3221c7bbc93b1035208e47888229eeb027414c4f73871a3dc61ed84209edf0f8c14a481782f203241f4819c8fb31f6440b4f6d897e106e2da85d4833705e40cd441988360e5c20c4f6b82e2163c1e581c103193da60b985b707ea069a7b3c2d70d861bd22ecc47b0941175e2ec85570bad) (ReplayFast.packedGroup 6 0x23dc455883d05c23a1431e87eb03e6418c19a8ec90c82449438485ef0d8a3b1437c911c85c301348948ebf226601dc3f288e510ba21dc3f3888511561f7c49588970c2a191489b833506f6084c14f8e9305c20b9413886d908c63aac21a84810d6a17ec3388ec50c6a11343a891271d9144de89986150d8e118c7558437086a136c24091371d921da47638ecb0f3643e687c86b0a29714ac8115137a26618542318eab086e136c7498ecb1e023b1c39591369e031c3c3cd873c8d8f1bfc76546858ebe0d946fa466d9d823b0c336845d1d7e1a14742804b0d8e3a9487987df1256225c78084591d56008c21b843521ea138c3cf84db091e3b1c6ee8ec91b1e0c941a38037215e37d288ccec505523a4a879d11900ed3c0602587df0fca24ac4728897107a07d431d8ec9121f1164755879f804610dc87a84e31e023b1c1928ddc8d8f117475f804b00f61f7c49588970fca239441e804b0ede3b2c76486c7066a0cec8a285331be91b1e0fa81ef0c6e0a7c76286fd0da51a16761845d1d7e190c3cf8ea5206e091c6fa8211041e012419a835b053e01ec76487df0fce1f943ee8519125622144728929112e243c42e880b02a6001412386430ece3b1c76586170cce116474986d90dfa3aac1718ec5086a1a1431986c68f3f3b0c3cf8e9300e21164755802300fa1f7c3f2892b11ca217444b90f2a293204440e514784da0f0a8a2c6430ebe11643878eab22863b1a83cd079112d450e01190f49e03008c21b90f509b63b1c30b8f008f3f0cd422e8ebf0c861dbc3ba8ecb1d923b1c1b2836106c6185c3878df50bfa012403d87df0fba24ac494889710161e7c0a991432233008c88c479f8e1e30ec61b80fd1bba451422a852d0a5e161433c83c306521e7c39f514589fe1e7439e51438a8a10dc88cc4591d55425e31d834703e919b67618ec11d5e013484b913300ee1f9c3f2888511ca22ac41e866d066a1fac74291191d4a0d6c1ac8ec921c637d288ccec1009a44cc03b87e511ca20f433683350fd63a1432291190c6a3b1476586fd0da607e47de8666a263143c3ac5119809a3b0489980770fce221445591191bea438c3f288e5107a19b419a87eb1d0a21dc3ef892b112e11342878ec91d82191419a8e9322623b1c89dc70f0eb144c68989137a27e0e12898c72b086e446a88cc04d226601dc3f288e5107a19b419a87eb1d0a19143f3888511561f7c49588f7226e3b2431c8769089a3b1c76587490c2e44c433385ef0dfa4462898c64503f217bc334866b1d8a1bf436847eb8c7a07d2336c04d226601dc3f38885115601c43368df521c63b2489d8e850c7a44e2336c7e511ca21743ef892b112e1f7449491431d4a19b48988e850cdf191481b466d8fca239441e87e7110a22ac3ef892b0f8e23dc61a8641226e14ac742875f02d218f438480fb0bde11340f98e93001619ac336866f0b720a9c25c88b701f224c404e87eb011d450e89a8ec90c72418c7428e9321e744fc3228e9304260a7c17282e10d1a43cc21a8eaaa283136c27c84371d5544fe2078e12a27b053c00581a1011603440758db8a27719147659127227218d476286fd1f7d44e6889844ca26f0d9489ac52b0eb944ce011911aa2633b2431e87df0fce1f94495888511ca23dc455883d089a07d40f98753053e17bc334866b1d8a448631f86d6a237118c75550838676420c03d50979d5e01347618ebf22523a9484b8e850c8a091c108835b2241425e75f8eaf009a18f489190971d2644a4752835d0c8218f4026807b0fca446c472883d03e60aa4897cec5225b1bf4765512b854e07ca894c04d0ede1dd403d8ecb1d923b1c3f387e50c82185c387888511ca22ac41e91251d0a449c1b28df50a2e113431a8ec50dfa199c0fc86d2a24f1d7c7da850f1d8a18d422651258c7a07d422683350a1e1d7a84bcdf50a2e425c226511b8c7a1f7c3f387e51256221447288f7115620f422681f30a1e0a7c88d51239d5e3afc02691219d92425c88b511f92521f7403d511d8c7a3ed43ae85fb0a1e1b3c226829f1152442c0f9511b8ebe17ec38486d10bde44663358ec4a22f18e428a844ca22b0cd476491138a1e1d72888cfe11145443e44288aaa21b13ec192813ca217239441e51098aea1282883c6590db21b6c7629105107220fc495888511ee225c4558435089a438c33f850f1d9217bc32387090eb144160fa90e903e60cd4764829f0c8e3ed42fd86cea207008c21a51018c7a36e403d87e70fca221447288ab107a11340f984b50a2a0a7c7628ec921bf191c3b185fb0dad000e0348e8500d63abc31e80631b72000c00082a721be07cc0d0883f110a22ac226850f0a2a059c1ae8ec8a1ff085403d50fd855207ca87dc6b321f317ec39e50f785ca0b8436f82711d863b2c3cd86b30d6e17ec240873d09b610ca87ac60f09c210da29ec1fd03f2085429e50f388b2118c29eceaf1ae6013403d87e7110a22ac6b9804d1d7e43cc22686390a7943ce75f85150a7b3b243ad870f0eea3b1a29dc53b0ae614f2878c70f0c4617f2877c4e3086d43b60238db8a1d7015c28e90e321ca054a874c34721ad439e226815121cb435445350e38c72147422650e1920a01e41b7c8e50fc90db61b683af06dd437e15381f301b620ec48f87fc82c700440068162a1bb088c86dc1f321b3420403c50d78c62)) (q (ReplayFast.packedGroup 6 0x185c387864122da199c2fe889d0db21bfc33488e51d86242c13c848f0d2545c62bd85750a6945be6c78ea5042a092474280590cbe11a423386631d7e3aac3ba876f1d8e3b2c764870f22da227444a88e5125220f44509124a2db00a421a8437091e136c7808ec2a2a70cec2348ebf0a2e113445488e5107a454c3f550f79c1a113242fcea51d5e217c87b8e8522a7087474950f79d5e217c10a8ea50c8a08442348ebf21ee37d41b29152a1ef3abc42f84691d7e191410a820f0422100c19a84671d56015c28b91691bba384c0a18ea5186e03b47498db90362103c0d1896107021dd4210895f06523b1a42fcea510be3a1402c863d21ee384c2348ebf0ede1dd47648ecb1d8e190430b86670db21bf47498ec5081e0aa48b5c1f305ca41ce8398836a1ef3a1431e80591d4a3a4c32f84691d7e1dbc3ba8ec91d8e1c3c87b87eb03e60cd4154912f9f6a3b1287bc70f0c7a016441f8885115643da42fc2490c8a084442f8df506ca3b24234876f1d7d217e3228249041e0a7c02b8e1308d23afc28b87751d8e185c3338e93081e1b64172885f110a22ac2268635225d45a601684e301fa10dc0a9889522c724a4405515f8bd6455e19d81f48d0b13e427d86851d5544fe27d8742a26f0c941ca5131863a0c4c1e15127a22e19b484951238cd61a4a88dc3250275442e333861908d943fe07e8152a1ef44c422650f3806e3e023d1c35107851b1e1a390e30fd619b688588a88a5b14b42c242e18c7a0cd41ae87eb1bea20fc28b888511561132002cec105c200148af8005042a17fc32282110cce0cd43d18ec90cda3a9481b8df521e63aac30586c71d8543ce23184591d7e446475747a38c8a458c00246858c1e3b1a29ec04d222d00162f58685000a1e8c29e8ec90d0a001422e8ebf0c8644dc3b78ea4a0bf1c4c1e1453d8bd61a14002853d0f473a1402590f28a7b1a1403d86c70fbe24ac44b85ff0d0a00143218c3b186e116475580230c1e3b1c38785fd0cea14f43ad879f86c20d8c1e1453d8bfe1e8c39f873d07c6136c35b8481086500162f58eaf009a1e7c757800522460134342913300ee14f474291691d2514f688d8e931d92013489980770fce221445590e31bea40dc75287e511ca21743ef892b112e1a142ff860f1d8e14f4109829f0d8e44fc87b8877a0123b1229ece931d92013489980770fce221445590e31bea1f9447288770fbe24ac44b86850d8e40dc7529133066a183c76385ff1d961e6c29e85fb0d62120421984db0d7644fc17e83848a7b1e6c39f905f05fa102c1c240059d5e013434285ff0bd6449c75f853d1d0a455c752800521fe199c36c86f91d8a3a4c15481f3072620dc205892910b20b9287fc04d1d2643fc8b4c5eb0fca239441e81f3053e0aa476291678df24302002c33506ba00146fa5157a24e44a475f453da2ae3afc757804d00e214f2893c04d0d0a17ac89980770fbe1f9c3f287dd1256221447289290f8e22ac41e880b089a143c8938e85224a1c3c8b451278bfe449c899916722d33b1c307911aa2cf17fc387875f066a07e41b28df5227a03f46ee84fb1e023b2a342cec30c163aac22c85eb1d5e0134342879f8c8a19047428ec9224644cc8364685809a3b0c3058eab0c123b1c2318ebf00f61f9c44288ab222e3b2438785eb0fce1f9444288e5115620f422691250a1e145c3428e8485c33b043cf82e0a23318e4002479f8f3e4464322915ea2c324ac47b85eea0bf1e6c82f873ca233185410a91268f3f457c88c91610f3e3b2410a84591d563afc3218ec30422083c8a9833508063a9481b834f1bea14648b3479f88b23aac0118ebf22d23a1402582231d4a45943cf51698c86458e10a91630421459e0248c3b186e008c03a87df0fba24ac4948897101643d421a843702a63b1c24784db09c603ec6c78ddd006e0c9400c813f0126064c1e1516386b6458a8b2d07900e9458e3368ea4a2c3117488cceaf042a19b4752911922bf3a148aec21f1d25456628083250e8500160268517000a113288cc04d0c8a40dc1088df5066a0d6c76490e30a3a001645088a7125224343ee880d00ea00140a9466d846a3a4a170cec10cda446417051458ce23b1288cc643228a3b248ac8ea5226e3a14025863b21e743cc3f288e5107a07cc88c829f0c863a4c15490c11d8944de30a9136a2b7012c849c63b2125456622e8ebf228a454e3b78ec880fb19c435a407b80f6000403e514588ba3afc8a28e85009643cc3ef892b112e454c4878ea4a28b190c8a291579d4a091c8aac35b0421451622e8ebf22aa0004024807d1bea1f7c29983651256225c8a2515588ba3afc87987df1256225c8a9c6150eea3b2c7638f0109b611647559151804610da88cc6f92231453e2878517204637d28a6c6f90c7e1b4288fc6f920110b8676082e10cd914f603d87e7110a22ac88f82110a7a084a88fd1171d92191430a83651bea145c22686351d8a1be4338906103f21b4288ec09d01f10b86757804d05c23a948a68e850c7a447c3f581f3066a453c89991230c823b2c37f911d2231453e31e804d223e07cc14f80770fbe1f9c3ee892b110a24a447b88ab20c63b2432091250bf61c242f786c51d8a1be4368511f809a447c41b514d8c2a191489bc247224f1b1c33342e1809a44a475f913300ee1f7c3f387e50fba24ac44288e51252) (ReplayFast.packedGroup 6 0x1db47638ec9222b1c3c401c64f0eb11a16001865504ae1a146fa8069100619446c7c52908a9200e001865504ba1a146fa82571ae63abc091c12308dd177621c855482470134001862f06b201a411c8c3b186e41cc226850f02d2059c00b801101f6041c086810f0342377400f80790fbe1f9c3f0892b110a247c40189071052384c09185550b8e17040e281831b1e3b2c2ee8585093211fc2f984448247000c61d8c3709b613dc21c8123024a3b1c0c0818305fa180c6c7838f0cb2032c20086e907ba3b0c14583c2a223008c001823921c11a166b980490006195412b82390d0a01b432884571d56181401180790fbe1f9c4958885112e241c21a8481221e3b242938454a21f000c22b8eab0c0a18b432c87650db21ba43718ecb1d8e3b0c762861d0ce2442e3cd86b08d0b35cc02480030caa097412b8eaf0c5e41cc871844d1d92143c34250b38fce42cc32c5101a1661f9a839c003047240de4508fd592521f7403d4ec18dd21962297d07900f114b6297852c89e313c42c249b78b4a141a3fdc9290ff5243e13c860b091e448a46ad07305c5227614f82e290f3005c07543138012053a002c93b10f20e8a001cec1000a000c18980671b7201846b9806b1bea01b474280451d26117475f821f02a201ec1a387df0fca3b2449588e5112e20f442085eb121d0c4e035806100da35cc02280671b723a1475282231bea0cec7498151854e01ec84081ee800700147608eaf0006017c742805b1b723a4c153863d00ba37d4709846922da3afa09cc4651d55000e7608005027235cc0a88e851d5e18f41898e9300c636e4022821f108220dc49487dd00ee44cc0018ebe9083087c895431382a237d47578e850c7a01141898ebf0a2e113445089290fba3a4c6b9821f00f50c4e1898d73226605440378df51d5e3a1431e804500ea1f9c3f2888511ca22ac41e844d22ba2102189cd732266011410a80790fce1f9444288e5115620f41894841808a1fac0a680e112b10c4e0228df51d5e438c764864102a23a1431e821503e64494749829f0bf60aa476286650da105466b980691bea210475f80651b7204e412386451d5e011428b8c3b186e05446ee889d07220e4c1068313063a0ffc1e182b9096a3b1244ec33506b644647644841827244cc0328db900d237d412386451d5e011461d8c3700ea1f9c44288ab21c612d47648ec506b60e441c9820d07b60ffc15c83c306260bcc6ee875f0a1e054600f80fd02a201d2402cec90d0b0d6c3ae41399d5e04e402f8e850c7a3a9402e8df5008a454a09ccea51d5e01146b981391d7e1a1474282230f9e37d40318eaf0c7a3afc6b9804500f61f9c3f2888511ca22ac41e844d0fd6143c19a91008f9f145c3e746859d5e35cc09c8ebf00ca36e475284b51d8a1a1410a91288d0b1914896910a82733a94022813900d2018c7428db9226618f444e4139a2663a940228df5100a3a147528df522660114006801500ca36e470981a300ea1f7c3f088411256247c44b88290d0a04e40c081c3081e3a4a452c6150ce21be435a46858d0a4502420cddd01fa01946dc86451d4a01143ef87e71256221444b88031156438c76484631d560544287884109b610dc09283030bfe182c7638ec30e1e12d48a285fc82a31f74494880b0fbe24ac3e3815101a2002a44ed0dd054e3a4a420cddd10823b1c433c60f10bf13ac21b48418c2e1c3c3a1873d0ebe0bbc1f3832c8f9f088c3e74805844601e4840850c8ffb088c31e90828f9f18f43e7850d86761faa284c33502071c3c3ad4005800a35cc7608461020513fe284856b0a190c3602c9126836f103c16d89d11f62264a093c1a31b71040e76080051ae63abc42f84671d5611a475f8251036e040c749866f1d0a18f402c8d8f005203d4186839107260bf41ed8127064a453c763844d222243d2093ce130c7a01646c78029186e37740cb84e30306049c49f8947100a07b44868943114e0394226850f02cd0c3602c835d221e3b2415491171d8a228c495889721ea3b1c765823d8c2e1bf483041039d8200146b98eaf10be119c75581b71b1e00a404384691d7e094461b8df500ae145c081863d089a228c453892b121a225c401880d21ea3b1c709823d1bba0c941c88395066a054c07d813d026e13fc7ea423d805203f427181830245040e7578ebf1bea145c02b8ec1000a35cc12883731d0a1914108833506b63b2429d90e312fa229c11e8767121a2104763880d122e054c433810301fa0c346ee8325136d06de757885f08ce3aac2348ebf04a230dc0768e931c2636e402990371d0a18f4153916d1bea2274887839107260bf43fe8ddd020e40040b485c3080206da3fec053005a138c87a8ec7222a113445188a1114a24ac494891f100623543fe8125024e152c00481bd01b5445628785151d921904808510f8c7a0cd41ae81f71d9220fc8879116913b18f46dc8053113a22544728929107a22840fb844d222e44528b7c75d1d9145b602985170346113487388a50012247c3fe80daa06f36e47098ebf1d5e30dc3229037042237d41ad83550a2e068c29d81b112cd217e752885f0bfe022423484671d7e3aac3058ec30ede3b2c76486ff22e5217e7528eaf10be45bc23484671d7e3aac8b68e92a2ef16a40cc516da2da363a8bac61722e71904333516d8eea1dbc7658ec71d92))) (q (q (ReplayFast.packedGroup 6 0x22ac89c44dd82460cfc75f81271d0a37740018eaf0c5e13746fa880d0e123b1c30187651d923a4c11088d1112e3b1423283350c8e3aac3b084eb0a9e25ea44bc0030c06048c86b846510723aac495802d09d64092384c00312061c2243bc6470eb11c263848e92901b000c31782150d8e3a4c76487091d8e180c4688ec50c8e202c442883f21ae441419a86d90eba196428790f711f9202e001862f0f8f241c43b47098d8e3b2407e80030c5e048c232870f1d5618140168709066a23448974709800618143638ec90c5e435c3e38839220e24ac76188970c3a3b2c21b84db1e0113760918ebf1bba000c02e870908ca3aac302802d09ba3b1c3b284eb1d9210dc1ae852b11360e440b4890d05fa03ec7f444dd9bba048c75f870908ca3aac01680030c5e137422688a3115224ac47288f7112e20f4482880d1206048c2328eab12fa14ac764874b1015203600189030fd51376287880d0286000c48180030c5e13740fa490384423a4a384c1431d7e000c384914091a30aa437190768e13048c74982151d7e000c31784651d56181401688d1089a228c454892b11ca23dc44b8905086e196426d86e91d963b0c885861d0f361c2439e48d1842a143c26e87eb101b0cd43a8916e89bb048c75f84651d5600b400186050c5e30e461a8839107e137449588850e9223dc44b89071017442c76547c7800618bc09188ff11fa24ac49487c7101620dc005814f03ee033c14f913d00b636e2093c123067e091402f88051d9237740018eaf0c5e30ec61b87651d8e1f946fa80fd0a3a439c875833504160e441c983db062a0ffc1e18e13056e049a3f2c0030246091402f88051d921d947638eaf187630dc1ac820b04220e441c9864b07b60c541ff8ec507860adc25a8db8867f0cfc27e44e78eee3afa19fc5411d4a37740018eaf0c5e30e461a833f1bea203475586050fca3a14112876d1d9213740fa8335226913760168839107e24ac4428897115610d421b844d09ce13742dc84770ace234428f47e582460cfc6fa800300ba3a943f2912710eb0d9480247e58006449c00186550a56430c32787e4901b1194091433f9d4a37747578123101a3a1402f9187067d2036001822523090cfe6ee80fd1d4a048c0018e93046e461474284651d56181419f8ec90c9e240c108890d066a0d8c4068875029e384c2078977070a10841ef83e107b60c0c49f8ec7037a3e742a9897ea31342ec0d851878112048a8c2c0030c5e048c363917b0ee63b2441c883f1d8e24ac4428465112e241c7558605005a441c21b8ec309b61a14765433f867e43aa481c0030c5e240c43bc8770cb1460e1ad8392841b0d6c327820c918f24c446351818db619628bfc60521dd45f67d28410a207193c1ad901089fb440c75f410f8e22161408784d889e713f4279510b8006181421a85ef0cb2120433486d90cfe3b0c30e910aa2f718c48ab512d87ce0f0a887c6d90f7141ce83990d6a1db0d943f24d7380d20d94850412382463a4a3f2c0030ee61d7c3878ec68d0b187478041239ae6048c342910f225a1f946fa80030a1e43b4757853322f91f9600182390a1e43b475791811d0a45ec03d80030c6208e43f288e5107a435c0f990e9066a0aa47648ec50ee242c4763512da21e35cc0918685000619548968256a2b345f4001512d800645f428790ed1d5e44b4328915380061dc40818ec6a25b45fc0015103a206000a876c0030c5e013489646859ae6048c8a9910f22b245ec001823923023a143428fd59faa20da342c0030c6208e434290ed08a94606001816b22ff0d6c8bec76b1d9145668a980030caa095c8aac06d1fe5454e00181230a82195423951338a2e1132887c0030246440e3bb8ea4a1db19443248e8521fa3b12342c00300da019c742916d1b71048e0918ebf0d0a35cc0018239221e377400f90ed1d4a45ec8aa85271d9201e43ef91030fcd44461ad816aa1db3afc0019153000608e48888df500f64564764864d2266453c87651598eda000a899c64d22663a141b2816aa223000c893801f000608e402480790c9a44cc742806d08a92346468892511b9443e0918ebf1ae6456475291550a5237d402480030a4e3b2431682390eca115c2a78ec71d963aac192860522221aec32c879b0dd23b0a881c92b110a225c48380030472115c8878eab090218148815133800618c43f288e5107a453c89951559d7e456475281230d0a35cc8aa917b809601247428df522f30d640b551559ae6048c75f80030472115c75580230c0a444403c87df1256225c21a8481221e45528b6c631108145660918ebf0006454c8ac515d812a16128acc12300061db48aacec90c9a453c07b51538a4e449a8a7c06708a94516302862b0dc61962091c1231d7d44ce4208db8824735cc757804d000618bc8998122a0c7007c03b412382463a1475790631ae5450676391410eca3b228a0c35d2269418e001823900f60134001862f04721f943ee88e5125220f483187eb20e63b2288cc62322b141ce19a875c8247000c757862f1ae601348998122900b193c8aa4123a2323a947578d730006195440281231be9201688c8ea51d5e35cc026907321c6201288cceaf1ae60134001862f223244ce287912da0e61132894c0030c5e11342879118a24f1db4764487780061b6437486e310ee3b0a88cc0030ee6) (ReplayFast.packedGroup 6 0x3aec75c904b1d6d434e2718432831317fc8304187830e06243f250cf87520672861c05d216d0d461a881689da312cc22a86491da142163248454a10711947544ec99d821bb4764507f828e1f22839d04b1b853a2625984550c923a22836c67121e13b5625984550c923b52829cebf0eee36d42328dbaa0a304b40894eab80523aaa825c70f10ed411e74a85191d3d25fe4ac8f9112fd40fe2ba85e4a05f18c431e8eb2a04b101c0d8500583621014203820aa0070f7c0cd4ff1880206c27f4c2f102253f96320913a9f9317ac21a4fb18a0a15ec2514fad8aea17827cec5170a323aea7c9c8c111313e462e081b29f0f1ddc7514f839d62173c7084eb7896612c475b4f6988fa026a793cc3118661612780c48b08693bee7598e8304423a42765cfcd1d7d3b2683a8ebe9d8f025424c903a9d8b3afc302802d11fe3f8421b4ec3866a408a760c051054e18c40f94ebf8c0a1962757c6ed0dca3b52336c66d0fd53aae24590589d4b0ca42814e93815e0062742cfbf10ed39963da84289c7b041c85b8169080a384e2e08f7e9beb12c42578dc09bbb192c10749519d221bb4759493b9fca002a498c9d312d206ec4a8492b80b24492494c63b20d924960249084914701a44514151843e054248fc04b21b924761119082923706fc86749178f0640fa487c1791f0d225e31888969137180444d490d82f646223e7c0590f9d23ee3388f8291f3399471e48f1808e45b2477c6df121d2106025884091cb01548af46c780b21b1a286c0590a19238e0848efa91c31d9479348df8f06411a46ec78920a106360b8818c835305cc0d447998f061e620c7c171031d06460b88190831705c40c541ab82e606aa0d3c173034d06960b981a491b71e0c7c948938f063f223cac7830f291e5e3c18796820b224c08247f191261fc2438c89310e12066449881890c323c443047ed91e21fb23f7c8f10fdd232e47888ee916323c4465488591e222c23e8c8850fa11f9e44287e68f9b23943e648a991ca22a23e5c9170f9522be48b88ae8e1b24943864865924a2192462c93111891fce49887f2915b24c4456487b927621ea3f4c93b0fd120ae486882a9183247c4604829923e20a23fbc92b0fed1f0e49487c28e1b247438648c592361c322f7c8fb0bdd220647c85ee8acf238c2b3487f91ba159a43ec8df0acd21ee46d856690c323842b344cd918a13321d1c8810745200643e83a28fff21fc1d147f390f60e8a176c86105d9041640081048fdb1ffc082408f8fda023a3f4c7e9011d1fc63f9808e8fdf1fc404747cb8fde023a005c7cb00151f0e3e1800a8f9b1f3400547d18fa2002a6dcc79b0c3a43ea61dc5fb0d6530e60bc91768a9b153486947eb80b21faa3d5c7890f5530de2de904a846308c48294c3587fe3ec2089c17d02251c5e3c58716920f06fc7b4419782f2065a0ccc1790331067e0bc819e8cf71e3433d47a98f121ea23d3c7890f4d1e963c487a4836705ec0d941b982f606e20d8c17b03611eb63c487ac91eb0f6447a487580d221d2337c0690cdd23460368ff0906f16ac7d6429d80a601646d74127876e0ec41b4400380063abc09380591d0a014c6dc8123053a017461b8c3b230e20dc75283590416039415d82b720060f0c1c883db072520de14e80031d5e049c02c88371d09228e0b380e5041520fe15f86d28007048c001845f1d7d1f1e06e801889fb09148bc4003853a000c3bb876b0ee23a947648ec709cf14cc817429d80061f1c75281231bea0a7402b8eaf08be139a14ec7c709f90a5e14b83a905391f1e41f81230f8e3afc6fa805708be3aba41fc1230f8e228c75f47c782461f1c09c91588f8f37d47428055024e000c318812308b63aac30288d11d26088444b90d71d8a20fc32488850f8d23466fa8e8500aa049c4688ebf066a0d1c764864d22a5240e03084548fcb159c1d187e511c1234602a88d089fb234427e48f7805a45fa468c1231147117c09348978442234241bc0030eee225c75f480d88063e42405c85b05c91f96478888089bb091402f907f0c960ae415e84dc8e1309c405342e185fa04f2093ceaf0246000c0938ebf0eee1dac3b88ea51d923b1c09c870f1d0a1c2448182e08273017c1228804824f049c09c8eaf0fca3a144068ea5114637d447b8ec9106e24a447e8e93000618bc11088d10cb23b1436c8647220a202c450c885107d20de001880d1d4a228c6fa88f71d9218bc41b88a1089a143c7498003044241ca47bc00312061b1a451c1230066000c02e8107221a3b1c3b28ec906ba452a406c139000618bc3b9876d044a3b1c7648ecb09f61c3c3428ec3101a37d48bd883f110a22ac483844d0cb2143c36d88771d89203609c8123000618bc02e81070a56203443b89291d8a23f48c047e58246049c0198eaf0006017c3f28df511463a9412288051d921d9476384fb064a0e4409e833501f643aa451c1270272000c757862f0ee61db47638ec91d9613ec89488a911ca24143428ec31d26226e11b8ec08fcb000c3f28ea5112f1db4764864f0a5643b2406c837114207d422683350a1e05a23b0c47d094d1376108833f869e0f0a09cc1230006181409c412780063abc6ee833f024e3a1426e876b0ee23b24763870f0e12000c317833506ba37d428b90ff21ca1132384c0031f6a3b14749862f04420aa40f9883f110a)) (q (ReplayFast.packedGroup 6 0x1548ab44ff896203b46e843138c4a079a06dcd511a9a3d4406d8ed9006a0c4c0308db51d063d6c6cf8ef102d613fc328820f101a209227fce831eb636d406d8ed9006a3d4427f81e69b3f0c4c22d8e831eb636dc6cf4ea987c63eba741c461062537d606184a49b6b036c76c824f1eb63d441258db49b3b093c01a805f1be5253630d81e490e736747a8431386263d22412c1e509ff18946ce43139e760c4c79b80890102036c76c80351e2a35446a6846b1be6186c77881e703ca0f8c27f8f31043a12c46e880ed1b2e12943fdc48b12f113fe1898f3701b63b6421583211ec6378c27f84eb096237440768e73032e25346cb431388ce3d6c06d8ed91ea21dc47b1877708563cc206dcf1501b60c4c0768f491b2e009c13a845b1e76119c7ad822d0c0e1bb481a862f09fb404c47f865886273d246e880db08b612c479d40db89fa381479b8e7310e6085478a82171de2017c1168f5b0c8a084419a820f053e08a4798802f0c263d2406d8dd101da1d1206dcf510b9e068c06d8825112a0714877843721ea06046f184db22363d8a06dc04f0ff6458c18980da92ff15cc2f048739e923d4427e8e050e8a03b46e88e730346173c044897e8e8b3cdc0e58f151b2e0a5c25282750916263a27ecf371ea23c5402e8e831d523ac46cb80ed1ba239cc7a485cf09fa3cc42078df5104e21cc75981c70302068475b87451bc53ade017861321de0bfc75ac89f0fa6074a3a2c74520020bf419a83849beb3c54741802f0c263f8480990ef086e074c6f184db05fa42ba27ecf371e9237d477884fd0cde11aa6facf151b6612c46fa4eb3881e0722758cf151d0600bc309827503a220cc80a843509163d22754c1cb1e2a00c40428d97052e09d44b84ea380b218f487e4e8985fe3cc2741c22d042e08a47ad8ef10cde3cc271ec22d1c790a3614681e09b6f3c5422d84611e6e3d6c7a482211b6d38f630981d11fa610da708c6ed1e9137d679d84611eb537ce322861b1bbb084410781e7101a07926edc62703cd371e31381e49b8b404c1bb81d29b8700bc0e94dc189f604f26dec7731ec536ee3bb8f509b6f18c40768d9709e21bb478a4d9f9e923cdc7a88d9f1ba236cc78a4db58eee3cc2170c02f086e074c26d82e09b6718c47644d9f8436089476c8f31085636763b88f629b37115c79b8f490dc23afa435c631044e07ca254c86b06911296252856d09512e2e01690d2921b1aa438048bd857e192c1094875820e1f1c85b44f5857e3772278cecb1d550c7627a84f0848b03f40a741f180ae44ca0dbc90d03e2000c45e8db710ea367402b82451b6a36ec28b81b70272371487188a721aa37d45c58b8900be192c26e8211066a43fc6cd8033063a03d40c9815301f604da0dbc90d117a36dc43a8d9d1b6a36ec28b800303e209146fa897d1b66017c325820f1b620af411b8dbd1b8227bc0db8d9e9b831bf46e34db5800607c448688bd1b6e09145c58b8908d236f46da8db3027237143b28dc31b8e36fc26e8df49b6b243400188bd1b6e37d423490e51b79091612482451b7a36cc8728df490eb243445e8db703e2017c0018db510ea37146e08dbb08d236f46ed864b04220d643b68db29bb7243400188bd1bea36da6e0c8751b8a37046de866f0ede36ca6e0c8751b8a145402f8df50c9608446d883591b6608dc4be4db5921a367c45e8db703e2000c10a8249048a36f46d98db10c5e1bb420790531202216c172829f1ae61db46e2428b851619d40494daf87fa108a619c6ed0dc23a6a4f6c26d0bf9243600184b1121925462808444921b07c4486895113da30c46198daf048a04e475d87651d723af46da84dd1b7f0c7c20f83949b6b3adc0014daf9d461db43b98ebb222a3ae2049c09304dd27b600181f100be117c768490d83e227b445e8eb3121a36bc751490d8c8a384402f866f027224326d7c7750ede3ae47f28eba93db07c432a88bd1f0e1dac09c8eba921b37cc48681a31f3a259a4a8c9511d6611a4758495188be118476648bd83e2017c7f9429d843a14320f8c9511b5e000c0f88db7053a22f46dd81f11b6e36c42348dbd0dda11946da863d04423afc47e8e0d0daa07cc14f81f5066a113430288971b821d4486f8dc4934f100421348bf8a8e27ba45ec003011225446d78db103e236dc4d3863d053a367c2e78df513da36f42338db521ce36fc244860b098622fc45e8fe11c1a10c42a2844c93db1dac3b89072934f1bb437586e51b7a36fc8738dc083e336c422f846100c2116c6dd8dbd1b6a18c411086ed1d7e23fc47e8fe10daa23dc6cd84550c9a19246e28dc121d20aa46ce8ec303e125464a884b1000525a6305808d005209e40558fed0869254600189511d06018474449518112000c4a8846908c23e0c7088e91054e269c6f981a31d6e25a487385e71f223ad437e86eb12d5269e044895108d21184748846700ba3aa475880031f063adc8738eb509121bac30584c3117e3f84218854509c627b471e8dda92d325a481289a69d5b3ef4830495180063b5475690dd1d663bec7488951205e3afc83a8ec0a1bb117c0308ed09dab000c86e8ed50005439e31f86150df2199a872c76d0ee641ce8398dc49dab018476a4f879f0e3aca841c48920b13ab6756845f21053ab6758845b1d593b562598ed508aa1dac32686491db54376759876b0ee2) (q (ReplayFast.packedGroup 6 0x13a68928dbc89bf44bc03180671e76036c6c1916f1eb645dc6cd84f51de218f4702804b1d663d248bd83211bc6007c03c87dd0daa07cc07e87eb07ee036c6c18eb300960c846f1801f00f212b43ef901706463d8c17e812509be13a28bdc0db225e019c8b7800d03ce189c23744e981b6360c31e804b1d6644bc0668d9b0d7a352c6a782fd06420c8c6f18f63003e180c03c87df0fba0dbc80b87c90daa241409281f31d6213a413184ab056a215c2b351799fc2012c01186050f9210dc21a84790b2212e43eb887ca2ef366c89784f51de218f470280db1b06012c48e8f30a2df186c6cd916da22a4182759d12f1b36085427a8eb31de113d603284f49d67036c7598d82908717ec3a142af87be1082156c607004218c402387df0fba404c36a903503a623c443581f505d60f3c15682af000a210c141515f803e43ba8acc03903c9073e17f81ce91a7234c28f5157808e454e86c8ec0a29708ac308830500e6450641781d2a04b00f481242e18c260b8289ec5c31efd44e638982fa816f00dc2808019088a02dc09f51359b361cac83086171ec544be06d80f6a253189c0208ddc814f3f8406d8d83003a217c3fb81e303ce09c402080a71e6e181421b81190f91217e2ff86270c4a217c79b512780d20d641085125807a189419581e693eb12ec4fa45318a621152875cf310eee43aa88dc6071b691e763138041088916c66cd864b00da3d9426d8f370c0a036c6c180230caa446c76c823f1e621ddc3b98f511ec6366c6a88d4d08aa15442948e05207614843ce85b10d7606040ca82fd1bc603f4090511b9b3601b426d80db1b063cdc01182150c9635446a681d305fa1cac7b186bb0f3a11d422a85212077025481d51158dfa3d926ddc4550a5236ea81ed03d00ed44362058394a217216c17151078c5e0084882c60721a543fe13783c2a1fb008c03c50f789f61aec3ce85850a421c4408584d89ec31b4c6cd4ecb86de24146cd862f0cb21ddc36c8f510da213ec6dbc5fb0be61d0a6cdcf611b6e3b2c7ad8dd11b2e366c76c8f150c0e18ac37184fd1b6941ce02380769b3741cc7a890f706de24147b08ecb1eb618ac6db8f49095e366c79d5073a1ee1f7436a8f611b6e036c6c190731de2012c7f68f14a0e741cc87b836f120a3d847658f5b0c5636dc75f86591e6e17fc301877700823d8c7988323047e079a87dc23f22f143de6db90f381b601ec6c150ed803a18ac37090d28a43148c29085849ba33d847658f5b0c5636dc06d8d831ba23b643038f150dc64392837c481086937466e8803920de3cec033809100323d847658f5b0c5636dc06d8d831e923c5438086e100f60dbc4828ebf1e6e43b4024804b1c0a3bc432890f308a943b66db8f611d963d6c370862b01b6360c03d836f120a3afc79b87dd0daa3fb4778865108aa43b4879c45702b23d440b58777047e3cc2876ce7308aa115c26a8f510a72173c2df89f4a1d7115c7a850e58cb2437e482836f00f54376280832b088a030c0f450d3a1c21962839cecb1eb641cc7b0506fa0de3d2283ac7711ea141ce3718f1490e71404439506f895e3d82829c61321dd3b560208df29d973d847658f3b095e3d22768c437086a16442638493115e21f2765cdd11b6e3d8406d8d831aa235340338f491daa0004024804b1c0a3bc403d87df08b23f8479b8ecb1db237cc01c803d1b2e3b446f14ecb9e92019c77d8ecb1b2e378c04890f29dab3d846db8f1501b6360c76a8de3003e01cc3ee86d51fda3bc43ef8fe11ba23d240338d511a9a116479b8ed11b2e3b2c76c80391be53b2e06d8d83003e184c8778eca9dab036c6c18ed50046116479b4ed59e2a3d846e88f4900ce36dc06d8d8300ee1f7c3ee87e11fc21b5442d88c11fda3bc48298d97012200dc76a8019020e3812829d053007a00fc76c8efb1e6d414e6a88d4d08b23cdc77d8ed91be7090c6f94ed582863d846db8f151fda3bc46e880670c86024401b8ed50426083c00c82f5048e0dac85d80ea9fdb18dc87e4ed5806e3c547b08dd11e921b946db8d511a9a0a7c17182e504e2102c7f68e73081e3cc482982bb1da9414e0c980370122019c00c810902520f0c15b8371071d3fb60488f49019612042618e730b9e3b2a6e8cfed1ba140be13a80aaa04b093430d90018642079a780c3011e013fb67b084b31e913e7606d80771b053e1e2408f838c2610d275dc637003a3aea780c61103a53bee3098f008cf711ec33d4ed59de218dc0f94ebb8562436a75cd08103e536de7b080db1b0636dc75d8d9700723ae275dcebb1eb6006c06d8d831e2a087c11a822b1de23cc476c866f008200f47028f371bc6012403a87df1fc23d24768c4af1d923cea765c45d1ea13b267a4845d09162e2c7a8485f90be3d8a761c0691be53aee06d8ebb1b053af6328820e9d7708e478a4db781b6360c6db8eb99db208ac78a4db781b6360c6db8ef11d67087c78a4db79ec23c5410a80db1b0635446a682391eb637cc03680651e7612d46e844ffa0de01d2146c31b0519036e06d8db71d6613fc7a44eb381123d246cb80db1e2a3acc22f846508d23cec79b8f5b0dda18bc27847f58f861fd40554eb381b63c5422f84691e763d6c1108ef1095e12c402f8f6109ea3742758c6ed0cb13a0e21a8fcd0cb136de22f8f3a9b6b009c13a81d09b3f00b417f81d2904b) (ReplayFast.packedGroup 6 0xf4897800f1e76019c6cd864908aa3d6c6a88d4d01923cc43bb87731ea23d947b184570a46153c312832b106a44fc87b80170bf611fc05684a48193121c76c803d1eb6002475980db1b0608fc1908ef11e2a18c40a788fd1202241436a885b06de21ac0fa829f066a0e3c20580c909be008c090414f829e0dbc0c3ceb321e5053e7ad8009090e3b6411f8ef10c623c54190803d1d66036c6c1883d10ba21ac0fa829f066a0e3c20580c91d7e048679b90c504e20b9a064cdbd1b35003e06d8d83001e006c011801f003a3cdc6f18d97090e3b643138f5b0242053c19080c8829f13e44394121890e3b643138f5b1e621dcc86e8f6281931e74056c1e9019204ea007c0db1b063d6c31784871db200248978d9b09be1f7c3ee86d51c1a458c226800f03e23d44056886b1de2019415f823f030a3cc419a87731ec644bc0c381a1048a053c6f180fb0241061e075895d011641fa0c2c0651179048627d8834815b0a7c2438ed901b63d6c26f87dd1c1a18bc00781f11ea21f8c81087e11052458c0048eb3225e366c73980ad1de2019445e823f066a3c547988773081e3d8c1c282fd02420684075809101f10486122814f0386378c07d8181007a13ec09f40ad9eb618bc26f87dd1c1a1134007851b0daa16e41b789050fc220a43ef87f71d6644bc0668d9b0d7a352c6a787eb07ee0d040a681490f8611e41318f15016e061c05640b788f21fc43f788bb0ace0e8c25c85cd081a071a007ce73225e3d6c31780db1b06137c3ee8e0d089a143c7028eb30daa003c77887eb066a21ac14f87090342018c3ef87f7202e1f84414836f120a02dc8118de31e2a217c0b480db1b061b5443582a11c0a18bc706844d0a1e3acc3f58335225e018c8118de307ee03346a580fb0f8611e43f887ef119a21bc7a483490dda3ac41758ebf0c06048409281850a8a131c276485f830602b2384c06310f205b2056cf5b0c5e121c76c8eb30386071416b82cf0cb23afc05686031e6e151c2408f631ea213dc3ce40b781b600241b9825a801f44bc03184871db2137c3f190210fc220a43ef87f70012366c45e82bf047e3c5479880b71bc6003c00b815501d5003e2438ed91d66036c7ad87731ec6189419a912f00c6111c739840f070a0bf40078d970122407c237400f881e060c0e181a101d6003c045870903d102de2438ed91d663d6c004823f1e621dcc7b186251b3644bc15f864b00c600f419581071d9607a43028f37016e140484c829907d204fa400c60700421f7c3ee90130daa40d40e9886b079e098419347ff804241ec88d448781b6360c2438f3b009a3d6c7598f151c22441a243c1cb001244bc6cd80db0c92019c22a84871b2e024412e8257117a0afc274835501d614862e181b489d322f415f815f01d5137e7598f9c890f3d6c6cd912f00ce036c6c18021039600247598f152236097412b8833117a0dbc1ac807700923812193c631009621ac19381f48013002478a432785d60fdc053c2b510a61ffa004c0db1b06366c89784f51de2012c75980091db2008403b836f120a1f7c8098fe1014e3d240ca8f5b08b23cdc309843703a6445489a41958c62181c75840a7832a3cec0538d9b225e13d4778863d01b6360c0048ed90042012c75980cd0d7a352c6a780770fbe1f747f090130daa38340e881d30fd607cc22683cf05d60fdc13085b907461fcc42882b505a2441c7ad84631e923cdc2558435086e121c2638860832b3cec0538d9b225e13d4778863d01b6360c0048ed90042012c7598d4b1a9e3d4403b87df0fba404c36a8e0d03a2074c3f581f303e20f3c17583f704c2200443683770691029e0048ed90c0e3d6c6cd85ff22d9002626f80db1b06366c89784f51de2012c75980091e76192422a80a71bc644947b183271eb6180c27484570a9e3cdc7a480230a5e036c6c180230a5238143188d9b009635446a68eab086a365c240903b123a14847988195064204ea274c0a71bc644947b180db1b06366c89784f51de2012c0048f3b064e41d47ad43279d66036c6c1845908ba3cdc7a88287804614bc87a40a789be002479d8d9b0c9211540538f37050e3d6c7b286fd0c36199a143c0db1b06007c6cd912f09ea3bc40258eb30c6218141438f510aa23d2403c905d21650a1e00f906320f245fa053c0091e760104313845908ae079c7ad8f510ee23d8c19190ea812f00e407c40099b3600247ad861b22d9002606d8d831b3644bc27a8ef100963acc04b80091bc600f489283211ec6079c30186271e6e008c03c87df1fc210dc39589728013025c6cd912f09ea3bc431e80db1b06012c759801f00f21f7c3ee836f0daa383448281f3089a0a7c00483231ec6180c80e40098b72036c6c1801f1fc2217c6cd912f09ea3bc402580cd0d7a352c6a781e7008200e479b8d970c0a10dc75580a7098e00248bc40979b3644bc27a8ef10c7a137c06d8d8300963acc6a88d4d1e6245dc2748de3003e01e448f87df0fba0a7c7f090170daa383442f87eb089a0cd428787731ec645bc3028f370082079c0f282fd062e0c9c1438017012e06b40b6428781b6360c00f912f1aa23534075901f035a03ec73983c302420a1c0c18d96a2df3acc6cd912f09ea3bc431e8f3101b6360c02584e91bc6007c03c836f120a247c14f901d8cb236f636c86d2812f003c04b901d03cd))))) (q (q (q (ReplayFast.packedGroup 6 0x46361f08fe2a3170194105505da0ba24ca8c4c3cf039a0e0418751878c4207928c2c0d90e1b0ad438684b89b8304546e047c387aa1f0c396881912724372421c61d10861ad28c0c5970f2d3f1e16d8fc6a2ff07ec1028390a2f7248c47a5179813a44fa42ac855056945de034820aa2df18840f1485590462152159c1ed056545b6393830ea2c3124c2ae85d086130b6c0e6827f07420c2289fc115032d44d60fc82c4a25f0bac1bb8308a25b16242a485d0a22b078c87bc6250c421eb27ebc0c11fad43d62a484eea1e709841688282a1d7073418450dd8d22165c3cc50b387da3f8a83ac59711bd211e1e490751112104c1cf839d05060c2c4328846a0eb2114431907484e70e841398308a1530e7418450a588ee124a83fc5bf0bc941d614183a1061501f630e807ca0bb232427746998d461a642fe4f498e4e3d22810c38b0841407632b86f69b370fac6cd4fe78b3e17827cec0bb016200627c0c1d504a53dc617783309b77030c3578dba9ecf15d4253448390f6232424184ec90c3218449b4f659f461e527b1c2eb0e5a38427b0c4131eb73e243cb44918da212427a8c0c301f13d261758e1187a6384279dc3f90b7605343a881ab06923cde436881e9b3716846cd4f3180ca0b2278ac4bd1ecd3ace1f48eb29de3134c0894ee384323b8a76cc0e305853b2e40c88cc9b371ebc6cd4ec98f5e179a759c5a309bd3a261498e738c42079a708c30b10ca24cc3ca4e0587b2166c6ffc67d0f2d37960ea832e9bc70f744124dcd817e3f2a6e0c719066136f623b84b89b773eb42534db580ca00626cdc6a71fc5365e49b8d83919617426a8c6a91a9f030c14c4d4b8b26224a490d00b09712396865827e917b0f844124745880e1d1243cc5470bad21ce04e867d0531217e08f8de490bb02740c848578b261c943ca48358e4a23d2417c133033520961ff84268fe30ffc16447ef8b46400a3f4c5730a051f9617580048f870f3c2c880a50efb047c0c8474581ca384a391c0e505911c3642b88ba8da3221449b46698c4a078a2e6cdcd1cbe068c6ff45b188fe1612291c935115e124a26fc0bf0339121e14982690d6111e630e873f0bf61ac2206c3fd070e3dc21c2c03d03c10d160fc82c285ff186c0f1429d8b463f9a131c5a30339071602581c4848b184c6da41878c36053e01a81e48243367c417807a815b041c01b8dc0811f00bc7808fd321e9003e0318f808013061c007808f08b23cec3ee86d5001202b4759912f1b360a7c15f8ef101b718f40f94009801e00243328f6081931d0c39e82ef2259023e78a80db1b063cdc011800f001219940568d9b0c7e3acc89780cd1a96353c0648f3b024201940318ef11c0a18f412287df0fba3f8480986d51c1a0a743f581f3089a3cc40a48341053e0a8428d824d0f921b4476c84790cd23d2430991611df610dc0e987230e1a023a090cf3701923cec06d8d830046003c0048665015a3acc8978d9b1a96353c0908ed90c26053c70282450fbe1f747f090130daa383421a843703a2074c2c883cf04e63d24241883f1de218f43f5844d068a0bac2dc84c70fc9091605684de829f44bc06d8d831d6602b479b802302423b6430981651b2e02440648f3b1b36053c274850f1de2071631e81c3a0e211320b2d07b1b69053e0908ed91e6e032406d846d013a184c0648f3b01b6360c01180ad001e002475980770fbe1f7480986d503a2074c139814f02d20cd40b287eb006e3bc46f182471d11059606d8d8300463acc30980ad00ee1f7c80981d104e23f8421b84db086a12043f08829225e024406581811ce615540b285c7034207120a7c00f1e92036c6c180230c263f8421a84831d66404c0e98541015a195489780cd1a9603ec08387c91bc61fa417f886712421df2090cf3701923cec06d8d830046003c0048665015a366c31f8eb3225e3544121824d09be3bc479887dd0fc218f436a8e0d105220940f981f5089a381414f83350a1e1b443848677034206b40d78e73081e071c0e185c70242365c01c809100323e7c7a4846d0aaa12fc25d85a513bd0486287800f0012090c778824d1e621b540568eb30c7a07d419a88251c0a060c8118de28193036c6c18023001e02b46cd863f225e019c22e84df08aa3d447a487df0fba143c7f090130daa458c87a8f6301923b640908e05029e365c2458ec90866378c26d803d0656041c35d8fcb027d053e007800904863bc406d8d83004602b4759912f0072024400c810702ae378c07590ef053e17ac0f94121801e00241268f3104863bc406d8d83004602b4759912f11ca0cec8b4843502a6378c24580fb007a42a46cb40c981b6360c0118f5121ea3d8c00780090cca198c7598d9b0c26074c21b82fd09b64292056cd9b001e18fc004912f01b6360c0228049009601347028ef11e76090c22c8ed908aa13a47a480910e89003e6cd80db1b063d6c2438ed9001e0114024804b009a38147788f3b21f6192c6dd8f30801f3c540078f3b1eb602b46f18f4901b6360c00f84df06de24143ef9013202e3f840048eb30dda032422b8f370c0a10d421b8eab1d7e12046cb86310b623bc2064cf5b015a378c7a486ed090e3b6406d8d83003e137c3f0885b0fba1b540048eb31ea211d43b8877700823d8c798823f06463bc4862863103ea09c419a82e708160e3a056c4871db2) (ReplayFast.packedGroup 6 0xcee2588baa83df09145bc803919b605440228801028607bc5d580ed168a1ff4237861b1496079a0f7c0cd010201ba0a8c045100231941228b790072160c0bc857102fe0184033806b168a2eac5fc815119b6128401180cb04e23244153821f1b6601dc69887dd0fc2186c32186d510b607bc171833b0db232ec126866682a301ac5fc8067175601845a28045100231941de83b302f6405c64882c3054e087c522845114ee05340a8501797562fe44008c65048a2de401c821508b234c4318891d1976324415388f10dda20ec41e885b06de0b8c03b8271003e43141908bd890032004032806d17562c3e2588cf89497008c812832317b2351c8b2886693ff08ec03d4801848a2de401c91c6848b02748f28bab24ee491c5a29271048a491c5a291e5175602744008d3123ee007402580770fba383436a87df03d6160c2b8809d094e05e40bd806700c633e45fc87fd0c7a1fac226824d029a052452589ff01421f22400d247168a007402580770fba383436a87df202e3f840f5824523ca2eac2c18571013a129c0be83ab02fe05ec32a86311d5607d466d901f0f3a019c03184db19f211cc5fc87fd089a48d427b814d02922f646a387ad12da1c9c0924245a48e2d1400e91e5161e05bc62082451a6208cc303927518ca012c87680770ffe200293ad1e51756027493a4245a3ca2eac04e824524ef319493ac06523ed0916620824519b6491c5a28219248e2d14025801d23ca2eac03b87dd0daa3834939c17b08b2118c67c8d250c7a1fac899844d03e60cd45fc850f053e1c22122d247168a00741228c90a4db086403b5247a3ca2eac04e926ca3cb05f40bf91e5168a12c467c8061248d4796066809d23c949c610f8c90a4df08643189104a4db016c8fb51d180ce4742935cf9308692a0e30082270cb128360bc817b150628340dd8a4ca4d3321468b8fed18b1499e2cd83d90f2d499664284af1901498e7bc8414a4c32ebc259925f896233f275ec06d1d7949762cd8796a4b721244465259900a14e25d7c5830af215c42bf8ba1175e12bc5ce525781ea47dc92ac05b01f1494e9298c4b04723182929c21f044e3232928d10111351ff66328bf919f21ff465d48d5855223547f650f18ce2191c878493b92760492927c51703894936245802904ea184c8ead1d503a113f688d860709f9492e8858830a483490466552498dfe199a663ccc718454536338914ca48f021c00c5233877a0ecc9194d1d844213c25f9c66f100a2fcc8718d1ca48b18fc88f5243895e2d228eec583077a15e41d985710afe05fc0bd82c523b949062578cdea47f19143334fd3895e32fa122cfd3048948f612390e6a4770a4c35b52398dfe2d5291bc04b21b23fb262ec45d18b93f4e7e98efaa46b05f40bc803d064204da5c6c4b5171948ce16291d096d300740118b68a46319149184cc7881e331a7fdcffb0d6548c6123866696bb008400e8b5c848b08ac12251bd807a46f2917c6d510822e9a916c04d20e214f2039c7df00e548ae694914519a548a602681c2a44f0d6412e52259996441c6175223804648868708ebea20f0134883521f8df6191c804511b845a446a90ec6fb16a9486e2939102a43319248045217a42e192c3238c70a42f355c3278c68a42b150423a508fa11e07ca909c04d089948463389086a41f341468486851a0148361ad875a89ff13fc871520b8c0a181c63e8041185148268098fe10036136c21b8c7d008230a490481d299471e6c651520989f213dc5df83051939481e0269205845e01e2901c22300f1480630a91fba3f6199a8ffc64308d947f62fb86b8a3f71bfc65151d5a3aa20ca8f5d1d1057e47ac63251f9809201e28fbd1c723eb021c07c51f3811a02aa8f8c89f0fce01ea8f7c04d0dd2180411c862f21a547b603880f8a3d7012c31890daa3d314bc21a51e782fe05ec15f80eaa3cb01c40794969891e25a28f1c087238d058e1ac8162a3c316dc8d351df85560b8a8eec0eb175d476e2478434a3b3191410751d7a1be226a477c8ef1216475680a8434a3a7474c15582a718d1474e2c185790ae215fc5c682a9175d47460bf817b01d5436e0bf817b01d60a7c86d51cf87ea10528e6d1cd042e08ac59251cd984e087c59151cb88b6116412b51c980b2225a8e3c17d02fe006246ec5a707ce2372894c65100da44a20f1c32303c547160fd81fd08a91a86052818e8d2f1a5c35085fca3873f2c01b90dc82bb055c0ae8018a3831a942d584cf0a9e10e48d485030bb241228dfc4cf0a9e14128dec32b233946ee13582c8a373162c85251b78d3e1a542fe51b58e621cdc2fe51b3880a170c0af81b4a36317e42f88742a35f11d4236864308a946b6202815b036146ae45c85d2a353196c227846aa34f06a4142c81b0ba50a061428399050146962db8a62a34707e416351a183f20e528cfc07f01ed466e1f687a8a16716bc85950dd8b5e43727e1c3c9059e466a76cc3a9074a07ec76c430f9f860c3a8cec62503d10b2e0ff8252858f0b2c1d882c691bf162c6cb88dea3370984141501d85b64072430c47710c14666263887a824f07e409382c4a32f03047e550dd87da066a184c72707ae1a2c3c98933126a2194424830884e703040cc40058e4e1a4486e8f8b125a24cc002886504e5465631281e4a327163444951918e5a0c2a8c7c4d50225)) (q (ReplayFast.packedGroup 6 0x23c490591ed007230a401d8c7d0f0e00dc5df807102a211d403d87df1fc2404c904886703a6327417e8ca30d750656492807b23da23c401c803700761e1c2c1809d124a0dbc4828b45055a012c0ca42ad86de24143ef8fe1124a05446258c5117f22eec37686710c92219c75f8c6d0c5a1874638870f0bf9065630389250fbe404c0e99035079e0dbc48287dd0daa05bc0ca926f10d62c343708261055a0c9a5a2cc2f1852309c30286ed0c621962478c7870b0647b4492815102fa05fc1228b450902127c6828cf900ee1f7c3ee8fe10daa351c82c8c5111e200640338b889a0b47b43c38b450b0609144928d0519f201da682c151093e120449287df06de3f844828d4720b206546284cf982fa05fc5f74b458b061e1c8f6892502fa05e40bf80cb04e22d1481a883306de01dc5f7c04500312d160a8817f02f2032c1488245124a30a461386ed009618c403b87dd06de1b5448288f110d63afc5f747878b0647b4038815102f205fc00d80230042007c12287870c3e127c22280cb08ae0a4461e8b4517712fbe5c4829f23a11e1e6178bc70c4229dc14881e90642096a2c1d1ed00e2054467c86711a86160c00d80230042007c689817902fe032c1488c2f1772187c22284f908e5048e6e880cb0522048a2c1c58317de0274492815102f205fc677804d00ee1f7c7f090131a0a032c13890350f0e3cc2682c48120b237422c1cbef124a160c3ef807a8b07404c6808071124a05442c181790af215c42bf817f0c3e127c22280cb08e613dc1388291206a3c9c622804d0c5e180c03b91011d613406038846e97df054433880bb017a00e401b803b013a24940bd8d010fbe01dc026804b0092332c5e58c3118aa2fbc302812102c632aa680c92502a2404c6808bc7244a30bc36c860703a61ad4182861d19c534068098fe1124a0544302843709b61e1c5e58c3110ce074c68082fd0c3a01ec3a186b506de1c3c36c89051a0a18b475f47878c0a24940b7804d0c5e01dc3ee836f1c1a24142268ed10f0a1e1c3e24d43924a05440bc817f190201343178d3100ee1f7c1b78fe1202624146a18d47019600ec01b920b18fa2efc32c843710ce1b6426d8c9d1b7229126a3c481093e416463e4d43924a05441388291206a30a2698c17902fe34c267cd1ed124a33e46a18d4d1a8e33f431586e31fea437c8a24ff5924a05440be817f199600ec00c8d25008a44126a3c09d124a05440b7817902fe013431780770fbe1f741b78fe120263834482844d1fea2c448088ed119be351c24f9035202f09c40654ed18b7218bc3028eb11da210d2808cb110b7218bc04e892502de00ec01c8cdf188618147c18eb11da311dc7684ff5924a054437184af228a441c798803b00724892798cdd102f205fc06582910005374624f8cce9a9b05440be817f0036008c0108d471a4a12d46da8b889a4b160c0bc85790ae215fc0bf8f271a4a332a6a3c17902fe337c6928c42971305e40bf8b991a4a2e22698c01b1a6133e667c8d43a4ca3252698c023004231f46148d25893e0a440654d0f8096003400d90da99f333e402591ed013a24940b78d0f16223494006801b007201dc62182ad23b934966878cfd00e224940a8817902fe345c376910718860a440658d13893e11ba687c04b124a05440bc817f0dc63fb444b88d5107a1814138836f00ee006c065849f2482333a67ccc5518d212bc62c4cdb8c06196265dc63d10811b3e33886fb0d9d32468368d3898cb2e2425a8c42988318dc7f681f305622e425fccc6118d245146284bab80ce03ca5bccff50f2d24960a8821516f22eac9298bf914ee47dc036821516f22eac5fc8a7723ee494c032892504722e9c67a84b11a1d24965bc8bab24a608545fc8a7723ee01944924bf997f232341198c2897f308e41158c3e97572de4525821501f22ca45a08a77045a2c8a5bccb79042a495c53bc03914ed2de6525821516f219145d58bd916a92eae5258b79042a2eac3228c4917b318549244bab8c8a185410a822b23f508361de83b3041a3cc44024b79a39a312c614821916512d16280877118892c3e01b80f094ef188414881e4949702048f14a45875615c435b86b50c3a1ea2492cc85172212c4640415182a2344a400d07920c507be31d892482a307bc5d58b0f02a2116c0f780f6848b05f40bf806d003105460a885710b0612840f7824516f203dc1de83ab02f205fc018829501951ff6309802f067741ec0e841ef992205f40bf81ef00ce00640f7806702a231041228b7901da2d141158021007600dc66d8bd90c2601ec3ef836f1fc224148af8d2508ba34c48f591451a8507be0a88c41048a2de40768b45045600840be817f19f207bc026807718ca1f740328e0d003200ec01b8cdb08de2f643098121197619bc1238bf909ea20148718dd083df09145bc83bd02a20eac14a80ed168a3104010858302f215c40bf821700b218f486d8077001a1f741b780cb0daa383448284a124e606546984151848a2de40be817f007200640a88a4517f105460a88cf90676324402d8b45100231940a88cf9043e1b1c6a6807b100231940a88cf900b62d1410f84af1a86191c0f7863d008a1f741b786d51c1a24140fa844d24e60cd42878d3120221bb432c86031a8d07be0a88045100229145fc81ef00fe2d143fe824d08dd29160a88cf900c6) (q (ReplayFast.packedGroup 6 0x8c026817d02f205fc53b829102920934065849f1ba23144653863d096224745cc8beb00c6006205bc3b923da111c23c8163124a02dc0b78baf24c212d468b416f82fa05fc6da4149848629da05bc09d009a05bc3e98195019a48cc03180770fbe1f743f086d51c1a20a42c19269089a12bc2568b1118d22fec06d87eb0a360a9415083410292053405b87c8832b111c5d79261032a31621dcc1230c7e0ee2405d00902a11f4e31a863d18d1160e60a8fed180111e6642815108f2320409184af248a325223cc47900ce2e441d98163048a0ef41618c4b0096048c321892502a21f4c5b08ebb0b051f4e23c83b302c609141de80670586312c02581230c8605444928d3100f21f7436a8c410b07459c64a447982c6471a0f5c481202d058e00691f7006e058c5df8039185200ec63e8123124a054423c8c810b0607ac63c8eb708ba32222c1c16308f2320400691f7007631f401c8c290c2600dc5df801b02462494625804b00ee1f7c7f0845d22be322229cc643223d11e600691f7006e058c5df8039185200ec63e801b02a2048c492804d0a7231e40f59245192a48cc25a8b9083d71914123920082c700348fb8039006e00ec00d8123124a0ef41d9816303d6191423c85830592083c12387d3009a202c4788b0d0a723192586ccdf096a2e62478c00d23ee00dc5ee84b5170d202e65f84b5172914e683d85388fa7332c5e58c31024232aa2c1c1510246058c0f58479001a47dc01c8037003624940bf817b01d602ec05e829f0b061bfc36c801b0cca342402687d300ee331c40587e08fa70134006807b0fba38346ad84af17e5160e32281510c2a1adc333824702a20eac84885830f361f4c6038bb717fe305c026914a908307040df893c8fa727642078cab1fa632ba2c1c1790af215c40bd85e5198e160c498878792c206f44a44583980e302c2578c1488f3048c0f586450773447c0a841eb83d6058c0a88123248a003462a8c6924662e320f5c16302a2048c492924503d6006c0069233175e065602581eb00ee1f7436a8fed24be49a20b1c00d23ee048c0b1845d0096190c01c80370076006c00681510c2a24940ca83b9177201dc3fe87df0fba09c47f086d51f063fb424088a517b90ee60258039003624940a880770fbe1f747f086d51fda0ee48af8435187a34a424087fd04e222921dcc039124a05442f5861303e6310c0e7c29f22cd0656025892502a22f1c6179063246e452c3ee8cdf19c61b5433885fd0e1e339c31d884121b62e620b1c123001a47dc01c816308ba00ec00d8925032a08342c1807b0fbe3f8480981cf194e414c61641cf801a47dc01d803700720eac1dc832d0afe15c4282801b02a2073c6178867171631142408c490dfe1e6c23c41cf924a054429c81cf1e0209c46718ceb0c5b1bfc6dc458399a630f465981218c26048229cc6131b3d08362bf800d02a215e41064195824600348fb816302a200dc22e85790afe06545e1820d848e19bc91e820d0a723fca0cac00d23ee00e401b8bb900762f1c3098bcf0036048c492815100f61f7c3f08fe12026216c7c181d1090209c4452800d23ee00dc5ee86e5032a12cc5c3419582fe05ec075829f176e103c1724163824600348fb8039006e00ec00d892518a22eec613861300f61f7c7f090ef18b9048e8f68925024632340ca8cd70046058c630862d19ea160c31e804b00ee343c91787dc8b07048c0b18c61009647b4646819519ae008c038892502a2160c03b8c3f0fbe188453b829103d23f8412d832106462f544338d388c5b048c0b18c61009647b4646819519ae008c492815102f205fc316800d00ce160c5d38077187e1f7c3ee82911fc21b54065912b09023f22316c12323da05f40bf862d187e00e400c462da3da058c0918c61191a2494025819519ae008c03b87df20263f8403881790396184c2c18257086e074c01b8bd5023e24fa0b1c12323da32340ca8cd7124a05ec3168245006e00e45ea8c3f0c2604843c38cb70092058c5fa4787824647b4646819519ae18b41228039187e184c01b8bd5004624940a880770ffa1f7c1388fe1202610d421b886703a6120426d8d3905fa18743a186bb0bf61e6c35a806d00e20ab4382462d832a34022c1c19519ae184c011892502f205fc03b87fd0fbe09c4118cfe120de032a0cac92502a205f40bc817f0c3e00ec24f8445019609c41488c3f004206546308245003233d4022806500d201dc5d38bf50fbe1f748098e0d03a212d487186111a6a34f490b8c90832b0084038804b00ee1f7c3ee90130daa07442f58611108207cc69c8ba7053e13dc8e88472824747b4038815102f205fc0ca82310036008c0108122846306542c191ed046218b43c382450076333a316c925008a01b43164231832a160c49282310fa60114316c067190a18b462c47d3846206543c3cc5900963214492863121b618b68a98ba0864f012c44b4231924a160c86f806d032a01c411882ada3ce03da118cc85228a345a0cac58323da24943c388f1001a00ec01b8039032a0ab4376832723ce08c430290df228a3afc6218bdd0c5a04846ab8cbf06b6428414f8b0d1132227c42d87d305ca074c205900e961b451443388f71aa6486c915423182f630bc5e3860719be18ac32c88ff120a404c1b7823123f2329c0b18bea864f01c407b42ad924a) (ReplayFast.packedGroup 6 0xa4a5d7c43909412eae2de81a8974f076c14b4ba1984620325cec29517330c441e14b958266067a49dc5a912752e461f88fa6971b16ec0d44b8b87ea06a25c4c891082d2e1e20283c296ff21247e1457f83aa15fc196482f87ca20ba5b9c14d16db16ec0d34b698af612825b2c68923012d8658681e5006a11d214dc3b705352d761f2819a96b30f8c0ee8b5584ca0a525a8c6c90d9617f20b2c22b02c92d36015914a950718c45414b498096480a5a2c58921e91ffe11687fe89d301a42744b418b4236ea59ec02f1c792ce63178eb0966b090c76145838b66160a1a0c06d068102de30880b69663038c8cf4b2d897646e2594c01f23f10c261c08308964b0f8c6f24b238466441a462c0271df51fb601690ee86a304341a8417580a244aa082c17502091f2e0ba87ec8f0b1e14462417782ee1f2a350c3d50d41146e1ec851a964300bc7c140db80b2036a0f1c62503c5219e01688668a63192429844df87d2137a417c5a9105d0a3601c828c963b0884760405780ae438a58cc4011c252c561e68f8a96233ccc3b2876d0ed63ca21dcc62107710c1618c8304841b188c1064b0d8082371a57cc5af2335061e1278186949701048624a458b1613042ea46a18b321a82506c59922fa1a824a8c599082a3e94350493b833606740488ffc924b0f642cd88111ef606346e088f4923b07e485c48f183fa1b2c73648a18b66163c2e9486b96ea2dcc2c2483b86f21062405c08d004a24ea3e9c2d720b51b3e3d88fea8c6f17043da85e48b07150c7cc434588060d122b3c4770b22159a2bfc3b7074e075414a4539879a215a28dc59b031d12b603290a0893b16b40ce44798d5e1eaa1dcc039052207a21d9c497093a16121a6c61d24210d2e1a6839d06950d0632884550b8642ec0da4305821244e2156c04b10d50a96310828f03c909167f0901305c1083601f895083d700bc309843682a30174811413f8a4e1d72079c61d21f102de18281d2808b05441de83b3016e292c0228b15167207ac09f8b350c8603cc16184b322ce2d22079c0f3016e292c59e81eb01f2054409f8b3508b22cc44928245029200dc5918b191d6e0834596413f949602dc59c8045027d07ae52580f308e603cc05b8a4b16722d0459486ed008a2c5407c892502a205e40bf81eb048a2c941538db31d822cc441d849f10b6032c13882e283d703e40cac03b08e9011605b8a4b032a019c59a80f3167a018c58e8065164a18f4022892502a22ce425791330d8e2d244558b511142191c06d829f0d9e2d520cac0f3016e292c59e80f902a215e42b88b39164217842e7819508da11d432181eb149602dc590892502a20eac1d98a0d17b2109a0f5cb3d0b9e05f40bf866500322cc459e8b2901f215c42bf80370a722c642828b4909c61b9457c419582fa05fc01d801882df184c0b740f3832a117c079419582a202dc49280f308ae2cc422e8b410c0a0654122801b01f200dc58c8039164607ac5a6861d00da2ca459c86ed02fa3e7405e82a5169218ac8a28ec511fe136c80981d305fa1aec3a1879b0bf61c1452242a5816e03cc492819500da0ab20cac457166211745a08b2916721bb459286311b663afc58a88fd00ce1b540ca864923a2115414f852903e6015458e419580ce48ca079ca4b01e505be01791d481e7065407980b7124a05440bc817f01f22ca45a0846f167205bc01d849f0dda032c1488257130107ae43383051d69065605b8a4b166a054459c84af243a2d220b7cb3502fa05fc2378b3900760064032813f89622c52079c0b702a211a491c80b708d204fc07941638c7a016436a908e827f18fc4054123805e184c0e840f3966a490c59c40b7816e11e40b18123124a05440be817f01e605bc677813f029230c401083b919fa1b940f58ccb17de06520f5c92502a205f40bc817f093e0064065804500ca09c403b8b9d0fc20aac885413f816e05bc079816302a2048c492817902fe3154025813f039629dc1488d25049a032c0118cab090201dc3ef87dd1fc21b5421984352126136c307920e827f05bc05b8c55009611e40a88123124a30c401080770fba1b5409f4195804201dc3ef8fe102f205fc3fe81eb1f0505be0b1817d02fe0064079812302a211640b1824508f224941de8179076605fc022806b00ce0b0c0ca91d302de29dc148824d019612041a0802300ee1f7c3ee8fe10daa10cc21a82a509b617ac31681f318e90d065f58c5119be329c31b891c854b008c21a85eb0c1e07cc63641958c86459a0b7c19502de333c934802321b106560bc817f1886337c01087fd00ee09c43ef80cb1fc23e1a0b7c17902fe1b940b78271019612040ca8fed107a0dbc03b84b300462e620cacc2718a200842978f8282df235461387fd18a103ce03891f71756249423c80b723ee01140a8812300e22db400e80770fba1b54079806518aa04fe7f6924519f902de0b1812302fa05e405b801d003e05bc5b48b5d16b2118c8128b7316ca0a9409f832b03290a96091816f016e007400f8b5916d2118c5b98b5d204a2d9428081958eea2dfa0b7c1510246058c05b801f0042008c30a892502de000c6178bb908c6127c61e844509b61404622819509622e220cac04d02fa05ec5ff85cf00f61f743f18e0d11b2445c2a58c470eea143c28b8c2d17ce018c1ae816c82df05440918163016e)))) (q (q (ReplayFast.packedGroup 6 0x331a56dc58d0b122b6a89ccf791a01273e4e7854313a144ce3a88e00862f0f8c18b512b87aa0b64506511f87ce46d43d6510b876206d2883c5ab094135ce6b98534a20b02f400c505185e2414287cc621029d0a162f891fc834b16dc14281a4a1eb0fd420b4a2f8b1a163c2c58a2e946b16342c785891469210604480f68f0f21043c34bc39cbe18bc7264a5b8c3e2f0a523ca5b07060dec5234a1787960f241e68a169037206c0d34b998b6e0a140d349e58a8e15244f2431b86362e62877c06300ca3252711c2ab054e388a876c5f90be21cf2871c54912c91276060849c9b2714e41e68fa684f7364c13d8e94a1b715244bd50cb8b6e0fd4862c5d5103606a252dca4906fa296a576c58d0b16162457650bb8a92273a85cc0b901f142b62db83f5234d3f6e46585d6977f004c5df45839fb6160a850c5a909bd424e2dd814d03553e963508fa51a01423e052879880fb2be403e90b29ce70a6401e8e72a0f72c348b790d1094941be2d390490f513f261ec88111ef6146c92e809d1f911d7e395875e9feb1c647fa506d8a3a37c257dd0d1070a065a564c6250e7d2b1e5638afb15912b1e3938ac6a0a716a40ce42fb83ce00542fa82fa9b8f0fe46e3477d87a216543be50219f12416a80fc5c317fd405e1138ee6958f1c9456346698cd245bc3d347938d161e4a808c2b11dcd0c2e1e3830aa01f0f343cb47158c9a1c527fdc261079e1fca7fbc3df134d1e4e39387929feb04541854ff3a1ba470c09e4feb9ef62d9223cc3eb08f13f4e1f583c29e530f447944dc1852619c43bdc6210d611d7e1e88dc11d81157e3a885450ef50ad615a870d10a2157c3f944d189a21d7a57dc72b15f53f2633e82968fcb0fdc3f24fb78e261cfa7d9cde511113e660fc84031cd932463938c909f2f1e2c17c83c29f1f1edc6f14f8d87fa40827c5cec11f72352a6e0c11f1b81031e0eb80c7052d3e1e17a836a9f0710047b3c3dd084d1ca631e891e88470ff41c584228e3f1c7c39485ee9e6f190c2fe415f880a057a79ac4010d9d3cce06681431e630d141db891c9e533ecc4448f2786fe1052768c3d91da1046e08b811b0fa13c2630e8ffa9df708141614ee585ea0f0a771c6170cce17e439f4ed190223dec7c6830311e93b0e08f91909d830f442ca811f03193aee1f884149bcb0f642cd88111ef63792758c033026d2dce1fc8b729c7b17c439f4de58a363edc3cb4ddb902206326e8c0411bb5371e0a685bb06923cdc0d34dc19f9e0c2a648c59b07b2324428d4dbb85320a54189c039062536d667787be9b3f00e401b832c9b030f9c66784249afb101c2104d79a2921a826adc3ff0d9d355e1e4827e9aa71d44784428387920a0a6a6c75d1e69351e1f387390b4e1eb26a1c3db2121125621684949a7b153c267892788723fda438c871124d34e603482c69a6b188435941fd83fa0b1a698c78d228d34a6267854f0b4a10e42814d258bee1aca0adc15b02aa006268bcd1300d20b0a179c78b05e5344e16482c30c960842667cccf15f131166228d009a1f1c6c3e24d098a9e141a682c4d50b0934061e4841699fb1ce46034cf980d605a23ccc3d70506432c3cc4b8785de2e1a42ac26110a9208e41183a299eb09bc1e14cef8b561a943d64ceb902a0a0a673cf8911e92c862448b2099c710047bf4cdf8b4a12820afc5c302be06e242ac6c310a9335e3a884c70a8a053428f427d902a09f2648c8191921334e2be856f0a09333e19290dc99973e9420a4cc78b5e437419287ac995f32bc74b8ee31af932be657822704663a0265fc65b0e0132de02d805f05850c5e1db831705292e76148819e8ae31e241f18b9d052a15c419187ac996735fc77382191d4132361f18311191932be6b8821b1af13166222879d00760a4a0edc3e303b63162655c3d91f19329e0f68e26994736041168d76993b35ec6bf82211b013256177836698830f642cd8c4098e302746384c9192721e62646c289078532260da80631efd32161f1812f018a065a640ce1b1b460ac47184c7d855239da63ccc75165e08dc5a14c75965631ec11d8c8e98e31f6428d4c6d80ba05a2439c3d910e531a616482c30c96319602f821098c30ffc7b94c5d880e3e3a5acc6a316b131660628292972b16a45ca4255880609941f181d5071207e414a8e6d0df2095262ac3cd0f2931468538c249897075414b4c498cfa0a0a623c6a9052d311692d8fc2988719f43cd827f03960cba3d5c6a50f5531063cb8fb90a3530fe2b48f6690e73dec40883e30b36249428d8797076e21ca61ec78d04d20f0a5eac3cd17aa105a618cc151f1930be0be82f11f1d30b62cd83d9185a06325fcc0e917f130b67dc88f4984f3f0c40ac8491029305e094812f003130567d28416975f16945d74c0b88721292603c3e5215930062758ec497ff05740da4259813a3f0a041c1fb010609625fdc3b707520cba5fcc0e700312fd60da8f9f02d12fce178801896d3169421c8b690a05215661b83fb10a92fbe4078f7703512fae53b833297cf0b145e782c884df11ec23e826e97bb27b41e1494d807225325eac8891ef614e25e7c06504212f2e3a88ee4978f075412b42f385e60f0a14dc29b06652e761f18b9c83bb077414b4bc3807611125dfc01702d12eee6b28bb91c35240e23a890308d52ee602f820a976f09941f180451f2e) (ReplayFast.packedGroup 6 0x4a863b28008a4d7180c22b8d02a1d343a432c86ed24d543a63c68581078215dc2b78cf11a361c5483350aba5064aac58e86d511fa20f41b781ef042a48e43188659215631fc3768cd0a157012c87e50239a061d946834b1da5061e2c3c492a3042a4a0c0f792a1255e4ac4482836f2156012c10a928303de4a84957890506de23f47068fed163a18c40fa8335055a0a7c6708b9b256643a45f6806324de3334477850f204601dc00f8bc8a4df1e3493752b399c21e349348ce8a56348e410a804b1fda18c40fa8335055a0a7c32c86d925661d9495a8023055a0b5c90387df1fc24ac48a852b58f1633a47da8ce0a5671b4c6aa52b18f121cac3928ae7071a2b3a957c631009607d419a878b2556327c3b287711942322c3ad813f254a320a955c78b0f124a8a950c1ef25061e342c0878b078215dc2b787890c4e4a84956871519421d9495552ada4c21e2c3c48c83254a4aae9518c9ea54b1d946508647193212bc64352a1809607bc3189283042a3fb49528d190dda4a8419183211aaa2f7c301801f220319648809206a543012c7f686270c6207d419a878d0b020f042bb856f2542356438a8cff00f6444e3ee8e0d222623ba950c04b1fda1e2c3c4876525414aa6313878d0f120c8c0ea8d491702127c35c52a583de08549418631009607d49308647254a0ab414f807b254f18c43c587890fba0dbc706890511de1b4c36c86590ea2180c9518d5ea54b498432386490f161e2468387651a064a8e1918ac8a5432b246aa529f8dd22a0a94ec8ab0fce481a855c023240d07be941824d01122d0c631804b191e085468881ef1a6e3fb4372883d11aa0dbc13880770046007c66c8bd70642292a0f7d283049a02245a18d1118c6085494d90ab00ce192422a926108ea149c66c85291a7e008c0f78bf6a1570934044821519ee42ac930866d253a34fa855c24d19ee02245a182150c8e34fc3638bf7253a01044948063003a007c5bb90ab17ad4a7667b8b4319b2008c494529b8f1a0efc1da82c317521b5c258864919ed4a6636f88d4a52f49843248d3704e2012c64788d50dca3442336c78b0eb21d6c28783350cda23ba79bc78d0f163cda94ac78d0b020f042bb856f19d21c5466652938a5e4542948c78b0f121cf2947c01d003e2d6a946c7731a3549fe313878b0f1249fa945c773169d4a263b68b52a50f1ddc3ae852b19e549b693086270f1a16041e085770ade1c54324876d1ab21b6c00450ed8f121d949368cc309ee43b2664d27b19914a1600e8076a507022412d861b0cbe49f2940c7690ede34ec691927f89ee1cf293ec78d0f1617f293dc3ad076a1e2421087b8a4f332b43b98d02a4ef347c3b68cb092631e1c4985243a48632d293ac6250e7949ce3b68d06a4e31784853526f8c921b5a936c76d0ed632d2935c6e11906192464c52698c8e1b5a930c78d0f16189c2fe44318c1213842448430a4bb0a7c36b508d8f1a49746278ca90c62451475f8cc10db2423292ec78d0b021e2c1e085770ade497438a85fd0c924984932c76d19d149868a2876d1ab1497e6a2914519b949763108625113618c43b98c6e9137226c92bc7731a91494e317863118ad492659c8d1ea48f1db463952458eee1dac66252438eda34ba920c4af19621ddc2328d0ca47b317c6458b1d174948e6302860319c920b6244860b24d6130a0bac63d042e05d44168122a46f09dc0e8405180a2088415390769b2309dc6c84b7989821a245bc523587be065a919c63f0c96095a83bc63120ed2c3e0198b0ea4631aa4381522f87ea16dc822485581b22152915c3d70d162de2912c5b70b1a431275dc37b1d7548862e0840103694876011860b086d0cee13b822b06750c4e1918312a437008c11d862f2441485e37288d4a41f0304252520b866a1b543f55203803a480a904c02124d9481e0259203843e01da477c63d2115123e247802911dd480614f80da982b3dac0e08c14a0a70f7c82951fd8af615b428151fb93be26540528952a3db1694281501f81860a5a463c401203d0a6e1f181d505351e461f087b3084d13b616e8d00890b248c62a439b8a921c942cb8783098e16cc89688e711d2231c7bd84ed0f2a1e441cd848510f547ae1e682dd0d163d6c68051e7922a23b28f2c3e10f621eaa34dc1cd000519ee34d867a90f345bc43c4f27878e3c9a490c0d91241478e2d985470ba541766a5872d20b947761e8818ca3ab01948ec4b9d82f232342b78b9c99af16ec66b51d38042481a6d9c2211b65424e1fc9092816f00ac05b45318c2e48c21dec06b0a610eae1de80450cfa0eac14c51d18042000a002c3d7000921d60318874925301644944a0d87aa28325bcc58d16f1332e1e58cca9f2f05f47cb51cd92b206f449f51b987ae1e528d3c3d5031d467e2db8a4ea337004c00680ca9997332c0c74a6d8b6e16cc5364fb99f7241d27bac9250a360edc7ba505587ea415240dc81b0ba9464632885fc94b7127c52d4b9d87c60c845ce518187ce1eb28bec3af074a0cba8b7d0410831361e2478d86a2cf16bc3d64c79995e0c6c6478b2b044e313263acc7918e941461db82ef17cd2e561f28b949c5b134c8284d659aca38b41138e1a970f05ec5c3495187aa25428a9c6a71a8d31e663c8235047232e28a5cc17033545261e5818ea28f188435c50599d7e3f3482c4cc787ce)) (q (ReplayFast.packedGroup 6 0x1ac479b8cb121da1dcc68850ed8dfe348286fcb5b1a6a437c244848b241a43b28f8c61b0f1a1e2c8f8521b895e3512906c0570c361e343c58b7b14ee47c62578d45232318fc2fe4b7b8c361e343c48b7b0d621be48adc4af16f943b6245848900ae449487690fd00ae449453b8cbd24ae34ca87ecb6717021dcc5bb50ed80ae3cdc1908621070a2dec870c0bf02752f462578d5496b72f445ad90df9a6a015c5484b5b80ae12242458bdb14ee2d6a687c7711a1d435e5a382391925343e3bb8cc28eb7145463946c5809a418a0fbccd90c1e435c63180590c7a15bc3c4857d022a13ac433850b112a1b54706875b11de191c2878d370eba0cd40fb86c51a1e2c0a86bc78b0c9e48323adc78b0eb21d6c287835b11de318a855c21f191d363e3128d8ea0032c7c66c4fb58f121eda79bc03d200135863b28d8f1a5935066a087651ac13a8e111915a9b1f015c3c58789224a334c39e4d3580ae16042b784a314ee128266dc057077e0eb40f081e70c420a6253cc2a914f133260c18c12980307bc3138b5718c6015c5868c8f043e4a5a58fc76d0eca32a49558ce494eb35643b28d548db719ac36d869293ff1d945a7413f96962c9c1df83b5058a2cac110813e83df186c79b413f855229d202bc057027e07bc678413f827e2d5c31281ef047e090c688928d1961200e3278cad24e633da0f7c057027e08fc12181ef0c4a2d5c6568cf710063334930864f24e5200e09f81ef0c4a2d5c1218089085a11ba0f7c1ef027e08fc1218089042a200c58f8cc90ca22d5c93085ff1802336c373865911fe24147f0836f17da27fc6544cdb99b22fdc0118489009247a2600c06d0ca2363c23a4bc5997232a46618bc50dce3002664cb1f0cfa200c0f78057027e08fc1218215195a33dc64190df11352fb60119082963f2c7c40181ef027e08fc5f68621197a324c44d890506de27fa5f6cb1f00ae04fc11f927916af1e343c59190963f015c09f82430f1a1e2c67b8d330ca22c7a401c1ef027e08fc121878d0f1618a4930880316ae2c7c6994b57827e090c11f81ef0c524984401878d0f162c6c58fc6210bf92c6e92b8cbc900708544018ac9995233643b98ce4900717ac011848923e210d20f7c057027e08fc12180890f1a1e2c5a18b2f166e194440185fc80af015c04481ef166604fc1218b430c5e08fc59782150f161e2458f8773169e2d5c564873d065649ec26d8b1b0db23b1258fc13f0486022402b8b43047e2cbc401c62525151da6325878d09621b5c15f8b1683df04fc121808900ae2d0c11f8b2f24c2193c9444057827e090c02b878d0f1607bc31486390c6a34fc69b875b03f21b5a0f7c13f048608fc02b8cb9009a08540f786250c4e34ec66c876900462c7a0f7c13f048608fc02b8cb9009a08540f78cd90046200c69d8769163f34fc664850f0385200e011813f048608543c6878b0f122b2439e81d509b601e43ef8fe1243a10cc69984810d7107be09f8243047e32e43c5878924c2193c9408d3e80af04fc02b92610c9e07bc3b987770eda34bc93f8d5e8ec71bb43708c9883df04fc02b92610c9e08fc8768cc480af18bc026813f047e085402b8ca919b607bc75f4057963e04fc11f80570ec6013490d86d924f635823b1c04d042a1e2c3c4862521fa1f7c7f0873d09b649aa02bc62f042a40dc02b921286cb0cac1dc40578a1e04fc02b8bed24ca1e2c32783650ec5015e287878b00ae200c6744b1f827e08fc58f877319512c7e10a813f047e013401190e1163d33263c58802963f18bc75f877303df1b64664413f842a4a0c0f7813f189a2c7c629829118ae34d43028b3918b534d609f81ef01122c9c58f8c53250608541488c57009a336e482836f21f90a461488c5f255631bc454876518e522a63c588a885231e342c083c10aee15bc3b58c730e2a18941484b1f827e4a0c0f78b1f18ae2fa62bb86270ade1e342c083c10e2a31cc955876518dd2c7e044813f164e4a0c62681ef049a0854223804108e50a463b88c6e8083316c9558c6f0c0601349308041095e2ce463588fd120a191c706836f18e6015c03b8be9003e2ef419084f9215d04fe66d88fd0daa02249418291165607bc10a92ab169e1d943b88b53167e04fc19a835d21ae2c7a09fc78b027e3ed459b8ea31695336e044928305222cac0f78631042a2c749558cdb169d2c763768b3a91531934293875885234a0c95581ef163a1b5447e90ab042a4a0c92492a3253e20f41b7804b240618c43c687892472196436c88a90eca2e041488d48915307bc58e86d511fa085485586310cb21b64025928324924a8c44b929f107a0dbc90188a911de143c9528d350eba191c1c4925f07722df269ac78d0f1200245c18291852234d2952c78d0d9a19b46ac52a3a556327c3b292a50cda3282924c1ef21564a0c93092ab24924a9464f5249a50607bc58e883d06de1b5447e90ab255622a4477850f0096480c94f81ef042a4a8c0f79283042a0e24954875d0c061d9492452a3a5462ce43018b8107723522951cd1507722dc2855cb1d0daa23f441e836f03de18c494182150f161e2485592af25464ac693086270f1a16041e085770ade43a43018d031a5a1c543b58d5ea55f4aac02590fd19ab33943b88cd4a4d718148a850ab963a1b5447e81ef0c624a0c10a92ab2156189c930926b21d1) (q (ReplayFast.packedGroup 6 0x499430d81f70ff619b43c6878b1a2a1da468c86350cd617f432086451a3e316c3a48b71190e087c59d80ed096a2e8a3a4c60b23b6225470687c50e9223ba3b4c1f70ed21bf469047698f1a42520fbc78d0f1622740fb861b232107de3fd805703ee122424587691a6629dc5bb4769913a1fec0fb848909161da402b8a4d14ee1bec5c24a4d8ff607dc244866d1926435c11b8221197a319c09c842b00121d946a447699a6a1dec699876910ed07de44e8d35088e07dc3bd8a4d10ee323c23780ed151e2dda526cd3503ee1dec44e844700ae0efc1d688770ed2027414c846f006a3ef40f248778f1a0efc1da86cd0da6192c16141f783ee2274336805710ee323c5bb84b1175213d4631821f01da2d0a43bc89d03ee19b43b484b1150a2e4c11c8237162e2e5c09c842b176a1d945d947698cda015c27a876910ee313411c80ed164d21de3368227044203b4595476996c608845af41f7913a1fec33681f70ed212c402b878b1926323c5c9860b23b613d444a8c4d1c1a089c11288ef165631ec287842b10ee41aa3b4c1f70ff61b64258809d113a19b469a80570e0e2a3c11c8eab046e088444c88c10986171c8538a4d09ea192c3b48b9718ca00d41c38cda949b02741df83ad053229346334a8f813a0efc1d682991a66293613c8aac83ef227437d8621113a19b45268c7703ee089c85541f798ee19b46528221168619b402b8221043a32e42158f371a7635045eb81f71a7d2a165d48b9304422e3a526c78b242122763368d350f1a1e24257889d149a351431086b919322a145a58a8f1a6e08dc1108cc118d610ac09c8a74951f1bfc6ae4a858f1608e410f8d3718d6191434c4a4d895e1fec3058489149a2d2c026802322ca10d2526c67d113a12bc38083bf075a061c2588bb101da0a6244ec4af0ff634d43bd8d45091232643758af28ef71e343c4877a8ff7334452687fb19b2186c44dc78d0f1646423fdc66d18fe015c11b8239044232a45998c5300be201454a466d9a6a015c3c687fb19a219b45e49125113633643179239113a2dac53b8cdd0dce1964480885b18fe2a1479b83210be20e1413882e3053e12bc36b8ce0950b301463f83ad076a1e2465484211509227604e889b00ae1fec3368bc9224a00f466d83211591226e3fd8d350f1a1e2430d889d19ba226c358466d8ff6334469a878d0f1219b466e86210d62293437d8cec8cdb1fec44e8cd90c5e3344223846f151e17c43128b5b19d22dec3368c5296f7339466c811502721dcc5e24b5b8ff622748004a8f913a1fec66c8a8f152b2c7c67447539c1a1b543f588ef0ea61f14550868315212a3e3fd8cd10f1a1e2c2fe8647149b12bc670489d80ae1fec30d889b19a231fc3758a9e91371e343c5925e8ff734d402b889b149a227430d889b0c161fec01681151a6a015c547929109b6334c21b889f0fce2a542348b3a952b013403c4a8f822a1e343c5856f0f1215f42858d1b09d62a3c54a86890bfa196c549489d91361fec01681151a6a015c2b787890afa2274312850b16b618bc5bd8d1b09d62a5454386891d892dee8418fcd16f52d6e6888d3b091213ac543489d913634d402b889d149a344244ec89d113634d402b8b5b09121b9c5464b5b8c5e226c3fd878b0f12321c3748b5a913b226c30587fb005a1e2c3c486d917a218bc32c8ec511fe136c2758fe1210622725e8c6d91136182c33e87fb005a111c02b878d077e1e2c1d68d11091210d42378899006a24240f28271224634dc843829901da4a6a44dc7fb1a6a1e343c587891136345431086b10db243b4688862f16b73b1426d84eb113b1cf468d489b9136363c44d8447113a1954235489d8ff6045444d8cd31a6a111c5e8846b1d7e47c244dc7fb1a6a226c44e8b5b17a23afc8f88d329d7f015c3c6878b0f1229dc3108b770bfa196c3584bd180ae122c54384eb1a922f448738d3a96b734d444d889d0ff6015c3178b5b091613c454386ed09d6327a5adc7fb1a6a226c44e862f00ae47342758a87097a3b1244ec78b0f1249d244dcd3500ae2a442a984bb15391fee69a805711361fec44d805716b644942be856f21be140c69a8a4d11392dee31786e71d7d227602b912516f645443c690fd1e6e0c842f88621070a34cc1388c930dda2ce4480885b095e351444e86d6a1fb015c89291cd16f6483453b90fca41b32f43b98d32a39b015c6a48a7717014546302860f1a752dee26d8057224a47342348b7b22a229dc3078d48a2a3015c5bd8a7722a22d1a8e6c057149b1224548489b80ae2d6c892857d0ade437c28184db1a6a346c3078a4d1a224094643889b167645460268c0d80464a4a526c05716b644942be856f21be140c69a8c8709b6483468a862f00ae449468d860f0aee0ed42b786e90cb223fc4808fe110b645448ed8b3b16e2226c19080ed070a303426f8f7f174609c48e682e30aa6036452650df96b6437c9249256a4cb1e343c490ed0d61495e92b861b204a1e343c58d2124f6497e32d85fca4af111c2375249a1be2d6c9248c86951f2a3c3928a86a49300f402b924906420e148708cdaa49334d402b91251a3632c444d87751a19226e9068057224a226c2348d10913732c468a83ad076a1e24317889b0dd2240442d8421181a2a162078a8515021a4417351db8052476a906c057224a346c3c687890c42) (ReplayFast.packedGroup 6 0x1c1c3dd840b044e33dc6478d3b18c634fc10f82e70c121d4c42c42278002089c6268c5704720102113c05700022c341388a83044e240442d82e7255919b61df83ad053117fe000845708c619f402b8b0d077e0eb414c87010bfe1bac3a482390cd91d2602b8001161a030c3ce8a8d0aa612ec54d466d99ee19ae2578d368bff000422b832799060a462578c98830f015c0008b0d030e16042b7867d03ef030c25341878a9e1e72000c18705222d5c2ff806d0ca207dc0f7800100e219b41938cd90046122421a889f0fce115423a852917ee149e0248074864f061c1488b570c4a015c0fb81ef000201c43368d35064e149c64f876508ea22a46504527891208e45484327830e0a445ab862503de2b240c3829100ae05ac1ad8a94852307dc0c381ef000219b419386e70c020a4463f8c5300962c5c44b829f24de3382148c66d03ee00040c381ef064e1b9c5f68fe111fe2a0c626823905224232193ccd9191e318c011860b0912227421a41f7830e07bc000866d03ee337469980230c0a0c9c6338c93081f089c31886ed22010c9e0fb878b0f1a061c1938d450c9217f43128d490002337401181ef1a6619b402b8ebd09ea0a7c2078c93175a1bb402380770fc2216c1728765081600248c18b1a864f07dc0c381ef1a660c9c6338b570c4a35243b88d2700da194422a852725410c9e0fb8cdd030e07bc69986050002012c44b8c9283ef19ac0c381ef000219b469a80570f1629dc310877b0e921a645ab864903ee122c5bb8b7d16c62d7c302832683ef061c31081ef03ee1da466c46db85521fea335cd3500ae2a44207c40f030e07bc0008c8f1926089c3108b571899103e0c381ef000234d43c58239043e34cc631877b0e92194434c4187800201c4237800103ee3334011866d0c36103c67d860b091210d444c8909030e09c4335889b19fd19ae36e9122830f07dc666866d081e33ec24480010046182c21a88950daa186c02b878d0f160bfc2fe86410c8a19ac6838c571a063a8c1918cac800319b40fb83bf075a000430d81ef166e061c2078299113633fc275c0ed0f89103e0fb81ef1a6a1dec37f8d0a800307dc0008b370cda07dc6668cf70db633ec02b8c8309d62dbc2078c571b6603b45cf47c589662e7a207c1f700ae19b46668cf70db633ec64184891a6a0eb41da87c5195a08dc2078c088f8b07dc52644eb8dce1814247896909d633fc27a8b9e8db707dc666866d1a6a015c53b877b0e922dbc64186d904e200a42458eab11323f843fc88ff23e62e7c27584f519fe451411b8a4d195913ae62b92531a3900063368d3500ae000427586db168e2ccc53b86210ef61f145898b5716561b643158d1d164d1f163368d3500ae1e343c58a770c421dec5ab85fd0db218a43248b7d1932347463546db88be34d43c58d8f0db61dc43b58d491abe1dec3a4864d0d311b6e3c68581078215dc2b78d271a5a18843b287151a5d13ae000866d1a6a015c3c683bf0f160ed46998cd914ee18845bb8b570bfa323c2458c630c9234dc16282a9134100063368d350f1a1e2c2b7857d0db620140008cd91a6e122432485fd0c4a34ec22f8d230a06138469185770ade304c2f085cf15d100060008ce108be1e2c3c686490bfa189466a400188be00045ab86250cda122402b84eb193e355427a8b570c4a2ecc696866d1a6a015c2bb83b50ade178460c8f7f0b9e2a2c53282370346330c87d8bfc89d700045ab86250afa15bc281866d09121b9c33e8d3509d61c043e28d2a89d7018402b85810aee15bc2be84f5121613ac2708bd319162e944b4886b15020c8487090d09503303c64583ad076a2a3c65a840f8842103c540490b80ae1944543845512161dc4547cc8b046e32d2485c0570aee15f487d9258800319b424486e70cfa34d402b878d0f16242c32485fd0c4a0004637845f0ee2317a000c0010442327c3b8845f1915000631886490dce18043c6865911fe3f84841800124ba41da485cc6b19321c041108a8c900b1b6c3c6878b16862d2c32485fd0c4a2d3c385c7650ee22d4c4548b3e8db71b6c595866d0db62ccc2448b430dba1af433e8d3500ae0efc1da8a8f0e022afc5468aeb058a31d40338805255627fc5a946db8cda1b7435e867d1a6a015c385860112161c045558489091e117c57580ed0db62dd4312877117012bae54686bd077e0ed41648ebd157e0aac5424aab8c021b7435e83bf076a2aac07682c917363af40288c52955719f41df83ad05322dac24682791555242e33686dd0d7a19f469a8c7f0e02122457946db83ee1da401a805703ca09c42bb856f0f1a16041e087150c0219b424486db121640547558b830ed6117c6b0470b8cda1b7433e8cd90912323c66c86bd1a6a15bc2be870108be348c38586251a76140c3e2c4e115d51c2e69a86bd00ae0ed45ab8b6118c639b41548abe8cd718a431f864119fe341c335870b0f892c5e113804b20ed2ab615482ac951f0a7c1548ebd164d293609c842b2045227683c92068ff7087c0258eb9240d1da658f92948cdb07dc67881ef1a2219b40fb8cf103de34443c68581078215dc2b786250e2a4aac93b47498f1a1e248a3466d9a361d943b88d1f115234320fbc1f70cda1d2468887691a36321c11c823704422cec6588c5b0272419a3b4cc87047208dc59d842b19611d260fb8d350c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88454f41ef8aee0004313804108b611942be92610c8e14d43ce813f00a2015c58681ef043a07dc8928f371a1d07be2bb80010c4e010422d84650afa498432385350f3a04fc0288057161a1e2c3c4873d03dd08762bb80010c4e010422d84650afa14d43ce813f00a2015c586878b0f12139439e821c83ef2f345e08bdb17ca07dc5de421d9a06352464f8d5f18de07de35486ed0a2a088454b41ef8ee2352464f86a90dda2a4c57a82210eb6315a09fc04100a2000493080571ba2189c5868577076a15bc2be874908ce11946998cf71a4629dc5bb813f08563cdc5ce8d3b0a0e2f5c3ce84e50d5207bc0fb86471a7e14d428a8cc9146107de6318c8f077e0ed41628d370dca0aa456041ef99ee1e343c590870cd504fe020800108ce323c2328d230e9233dc9308cb9027e318c327876f1a7d04fe10e830d095e34fc3238d36808300043138057008204fc79b81ef03ee300400092610c5233dc5e6863f0c8a007c6418cff0db6315a0fbc1ef00ae0004313813f1e6e3744191804124c218a458682710f1a1e2c0fb8d03179a180c00f8c8304721bb420790e918ae2404482908710b60dbc67f82e323be2ca414f8b9f17e20d648c541f78002189c5ab813f17d2000493080571ba207bc3138b570caa07dc2bb856f0f1a16041e08715027e0c8c02080510c52012c2ff807706de241422b92b083df015c0008dd1027e0c8c0208b37169e07bc3858b42827f010400092610c4e015c3c68581078215dc1da856f07760a4459b8b2f03de2d5c38a864916862c9c1b48b53067a04fa148c0410002498414886450ca2200a148c04100ae0004586827124c20a446008cf7190632b462b863f046a012c90b8cfe85230104028800124c218a402b865518ea0a4453b82e716de320c6568c57003a1fec3b682a91a0e191c67f42e78caa0004930862900ae2c3413886270f1a16041e085770ade1c54324876309d60b9c63d8cc10db6313a173d24700961db465088d51ab10a4602b8001161a09c49308cfb192632f4633864924da012c46a8d448083000493080410c9e1e343c58627210e1914148866b095e35643b68cc08523015c00086271ba20c8c3c6878b0082421c93086450cd6000493080410c9e1e343c58627210e12bc53a404180024984020829116562c743728b430c7e2d2a148c0410db20144000926100ae0a4437686e505ce34dc6a28c6b0bba13da173c00124c218a402b863f1a66318c53b8b77003a41f43fd4291809a010436c80510002498402b8dd11926313453b8b63003a0a44647876303ee01dc3ee86d524021b4a020c00124c201041738c8f052318fc14842e78002498402082e700a2015c304863f0c8e34cc6318d3f14ee087c27589288c13061c028800124c2015c10f84af1a8a34dc27bca770c82456c6ac801d12510b9e5a1863f09ed010602084f70caa111c00092610ca6014402b8dd1009a07dc0c382e700ee00748ad8a7724350b9e3ee920b2225061e2578c6a80831954028800124c2015c6e88647030e07dc1738c67189a31cc53b84eb245a317c020876d189d0b9e02b80011ba219540fb92610c8e111c02885ff05ce32843b692ad18f50b9e17392068bff1954000862700ae007c2758a7700122f6c3b68f3719790b9e00092610c8e015c58682710fba1f8436a8e0d10b61fac06d88ef05ce0a7c1bd8751254e3312275c0010c4e015c00e928f1e6e17fa0c3c00124c2191c02b8dd116a61db4597832313fd014600092610c4e015c33e81870dba01445a186e70c1213ac59b460996562d0c1df83b516ae1924593870116960b141108a7889d7015c0008b0d0cfa0efc1d6829924c2061c36e805116861b9c3008b2b0c521e2422384eb164e182411086470cb22d4c47e80c30ea513ae0c380510002189c3c6878b210e13da028c6dd00ae0004586867d077e0eb414c92610e9213ac32580ed10ee1b643368b9f19ee320c62b860100a119b6275805700022c3433e83bf075a0a6407688770db24984323864b0dba18a42588b8f176a2ea454280590c02196447e86d51c1a119488b923c89d7015c0008b0d0cfa0efc1d6829909d603b433644eb8e9213ac67f474988b60002275c67d00ae000458683bf075a0a64000845b09d51b76000818724c207bc31f84670c1119b625884af1761182659b84f7895e2d2a198c5770ade49c20c3c67d030e13dc19845ff96ee2e0c3b68b6689ef000493084f703de192438044f78002498432d84f68bbb326410f8c6a89ef01c42394331830e01c402b8001161a09c49308331180213dc239863f0c8219142ee86090bfe12bc64145ff809617fa304c4af18ad17fe10f92988bbb15dc2be8535193233fc6ac8d2b18d6087c28a8a9689ef1bac36e8c8f0c7e3262198c1870aee15bc2f086e70caa061c038800100ae37443138b0d08e62d5c19881f7153612ec0618a8c8663000433e80570cda2c32113cf370a0d061e11386e70002498402b8dd108c617fc32581f7030e2c3433e83bf075a1d2414c422780ae0004586867d077e0eb414c818724c217fc3258463191e318c375821f0e9107de03883bf07820ed463a823918f1061e000867d00ae2c342c0856f030e154c0fb879c830f00040c385dd0db2000493085ff0c8e192c22b84630cfa18a402b8b0d04e237441d6878907761e7427b84f90662) (ReplayFast.packedGroup 6 0xa0c1cf8412913b227470e40c588060994164817907d20f0c17a82f7162602d605a80c500312ece25e8dbc9763190c8a74a3183f240a24fac5c7097e27d44ef434d85924844161432f97f20b220bfc2ef02fe1e2c0008a31069a0cba5d6c4010f212ea60a683770ea20fe47c24ba5a4c6069a5d1ce3f1c721dac71d4b9f8b8224aa5cec3f317370b3c7d2467b84da19ea5cbc40701ca06c25c9c10703352e3e3488b70970b3de461b4b83859e416a5c0c61710d12df61ef85a304c62dd40cd4b7b9efe322449d4b778b662d1a5bad22116be2c625b8c3cd1eb6105a589c26516252dbe1328ff916270b0c7d78b1305251e564088f7b19563e543ca4b6b9eee30da490c921186d1216393837f090913be2ca811f09dd0a3e144828f0785070e01081c296cf18f494e921296c7087c7f64b618046012c8f44b5f812200dc0074b5b9efe2d5e1d2819c96a72c3487c84a4969f16842e083ed0336098c8e18e13036a024400746b9869a19c439786b880a3184c271805096970f3416f90f4968f16242e9480b9956202c28d492b8b3e17920b1c647112a1b5470681630bf624aa5a1c03b14b6111431187ac812b19cc04a847e967f18c4025822f00422cfc0fa80790c0e37143ef4b3f809608bc01090d8967700f46f948019002457a27dc7af09f63b2259bc4c71667164c82e46ff804247e2359c1070066091230ac6150dfe1aca597c8c520f24a12595c04b24112ca60008c2a875b00041df8581075a15bc3c484a324752c9e0858f9f074a066a0bfc40304ca0bbc4068c2f02fe0eac6cf801921de3bea58fc3b707520cb258ec0b322092c6e05c8e92961f2c3c00c80af026d2c5e4bb837f12e5274e4ac8977037624fa4e7c9cf13a52c4e310921095e735945798d6b043e3882579c2390442358a41dc2df10752bae1e58eba951b39645468e4a921716344854ae981ca101c7fc4723880e1c8a48dc3cd12352b262e185369537033454d4ac18cae3c3a55fcdcb20223c72555c3ff1cd92a6e7118c80952f02fc1494a958d4e1ec43814a938f6e3fda547c8930a8e365a546c4b51b49123e305848e94630efc5184a8b8186128a0afc0e502bd1d261ed8748950f3b5c1108e8a82df09dc0b74a858c0a00bc1168e828a6f039429b4a8387520d641614a81813a03d253cc48b0912362253ac3f509d913ee57c84fb21b929960228c030dd23042526ce431b0e395a518c001052927fe1ea8279031d243600083bf075a0a52485c3cd208523562c783cb245d22a68208414914712ec2ea489d8432000a44dc5a50a15225e1c384248a4712f423b852290ef00046ee486b8b2a1cac7cd485987d61a9c3d344ef9d823b2c277481b897a4292402c0c11729200e2d387fb8f621a9c8c647c58d4e2d523bdc7b111b91da67c491ce8ec70e34214419f8b5a03040cf475b817e3e823a9c3ed033d1d261c38dae84e716b413947158e4a1b72385c2eb06ee1d446e346dd879a3d9236dc3d31f46352a1b3c2ef070e0ff41b346b58976237a336c8e91ef6352a335c22d042e3baa327c4012279187636682c68c1b0ffc83246098c1a48da2efc5a10b7e177a2ffc2751b29177619582968afb16dc1fc881a8a6f101c7bf45359f721a8227fc2d7204d12462cd849124cd13de16a8faa89d70f6c21344e5891a391221bc719022a30b21e0c67d06ab0274620433f8af6337a0cac03103290cee306833a867b1814011843520f241ca198c355067d0c9e2f885f70d690b9e02482e6861b181c32c42e780424812171c04909fd0a461ef8824844f0f5c345858d0f2d07de30e879b217d07be30591da83a307446f385191c9d074628b85151bd901063068040830f16742f0413f885210841f087b680af181c1168b3880a300bc21b404184ee08a40e8400180a20104686800124c2015c6e8818719620c8c68d87710ece04fa0c3c76f0eee04fe68f86411a21014609f804100a2344209fc46300010146028804119624a3493f800080a30104000926100ae374419180510c9e41a4000926100a219140208d1080a30104000805108c63442028c0510082015c0008d1f1ba20c8c3b28d1a80a3015c0008dd10646000493086470c8219340208c8719e2346c62d8d111a32180c8e440418002010423281f703de1d7400081870872000493081f70c8e193409f865500a2015c6e882270ef61c142068330844f486c67d41ef800249840fb86470c9a07bc09f80410aee15f429b8757044e32b42578cc0844f1ddc94392411a5508761ec8fa724cd07de09f81ef248a04fc92181ef830e0104000862700ae15bc2be842b044d061e09f86550082015c0008b0d24c2189c3c6878b0aee15f422d879d08ca061c843864f0ec6243429a81ef15262a5c0fb84af0a8a33ca0f7c5770002189c020845b08ca15f493081870c9e14d402b8b0d027e19543ce878d0f16421c486876303de2bd410e8c991a5608dc660842b1e6e35542728bde843b0004020845b08ca49840c3864f027e12bc679876b1a0d07be2bb857d0a6a07bc11b81f7095e12cc6568cf31a0e2e7c28c8bf106b2228a0fbccff1ab2145469541ef9906328428a8c8a830f00043ce804108b604fc32a8057161a07bc3b1890d153e0c9c000813f03de010422d8221030e315a0f7c0010f3a0104232813f00a2015c58681ef1a4e322c62f86a90dda)) (q (ReplayFast.packedGroup 6 0x9de11c8e3280b3115c73381cf00b238fc7198e5b005600fc60e8623041a120413b80092422127c80d84970e22362c1de8ded00921ffc90c8e170d5246f213bc6010dce0ab411f8e17004209dc1508608855b449475e8e17053e00842c342a19062404c48488ff0d2617b432c40fb8ee2399a05bcc6b1c4900ae71980b708ca03ec73780b71cce00ac70b82a10856073a150c2a11cdd073e3b88e7a816f03ec6ea8d6d003e02dc0e78e4f1ada38940258e6f0472396c207860100ee00243ee86d5155a0ab473b829f0c92144a0e7cd6d016e389407d8e6f1baa007c72d84af081e39dc30186011cf6002447d8e7e816f03ec73781cf016e39da0e7c30d001203ec737802b1c2e073c6d58dd509ea08fc71f84ab00b2393a255c2390c5e4944362430d8056385c0e78dab01f639bc1868e7709ea08fc71f8773067739fc47d8e7a861b03ec73780b78056385c60e8e5b095e0cea02cc77708ae399a015c1cf1b5603ec7378dd500560164303822d1c4a12ac6b6830d0012187c38488ff2026446c81a80b71b1609c473d849f14b61ae46338e768e1339bc3848e4f00ae396a384c0591c4a39bc11687090ca20afc289c6710dad0c366b680591c4a39bc116802b03961ba4304883320260dbc47f830d0dfe18ac6f68e7709ea489c0c244ab9cde12ac80988ff045a181c72d8b39114912ae88d8c72839f144c2558e1700b2389407d8e6f045a3754015804720e61ffc0e787df06de362c0049013120a187c24f8a5b206a02dc1388e7b0d721c2673b862b0dc60c320e7c0fb1cde12ac70b822d1baa00ac0e786088b0f08b4374860904ee492a255cdd50956007c28944ab8956144e6b6845b035a393a255c0fb1cde08e460e91571c4a06b419dce4f18ae115c11f82a194f6399a0d6c4b11cb503ee5958e5b01f605de2588daa81f7375407d806300b6019c0328ded1ada393c7128e33003e087c9278b4c81f72d3422c8e4f1c660cec70b84671ada30746298e25043e375400f804b1836308460f924f038a37b428785130a2201e43ee86d516c639dc72d821f009601e43ee86d50fd60cd406d829f0e1206bc0d682a1019a12ac0b480fb01f240f404e8ec702ee2fd42c3887c86770cec72d4b4d88c6399a19dcc6b1c4a375471986450056186423384591ada03e4727804d095e0cec5a68e77001239ec33886f914b6127c82486b098d701647194b618ee639ea452c45b1c9d01664528d6d00b2393c5b0845b1c8d2d8672d8b611b5622946b68217249a31ca5b0c8a51ada01647278e5b1b66118473748a598ee39bc6378e470c26012c10b8e5b18d62d843fe8e770902122413888a5001131de6378e470c2631da637c02118de39bc3038c7498df0164595c4591c9d073e419836f20e5016602c8c6f1ad9016672d802118f218f402c8217095e39dc595863f0fbe1f7480986d50c1207cc0e7800898f339bc3038c6f1ada31de0108c75881e396a637ce5b0c7a12c46d58c6f1cde05fc6394c6f896236ac6378c7381da362a637c217249a119c723417f8dda05fa635cb2b21022d8a633c6e30c5643925b7c7731c7d2d5e3bb8e6694f71ddc71f49d388c611a47238d6d0912182c011804d23d1248e2c687271246224a3c6c3ed22cd09160d981b10ad22d5a003c02301f6001c039c24500e513f627c8a5a869f0044006816885ef0d641a7811282ff08b427e40c582fa3e741d540b181ea100c13282c3040a1e3406282f7068a02c405d8f9d02fa0f0c1ee817f16de274a0bfc40304ca0b0c102878d018a0d145088265068a100c6318ff905860274550817f0b36146c40c8939112629ea5b7c15b20091e36201826505863fe43c5878d121a421c3518fbc85ef100c1d382f505ee3e745b74c638806099416182050f120fac6318f9d02fa3b92631c3eb0f12100c13283ab20562dba0bfc3e302fd2e261e5904291770dfc45445579176155c8cb8b8898bf1a949074c45859e3112147c001051d2cee0008b3a90d7047c4354c5d82f6317242ac2d110a9316e025920298af00048944c5380023b5259ac0011669313e0008df296c7012c5b14c4d8c2e42fa24dc0011b39025624d809497eb32245fa40058f060012622c3f31889311e1f2914a875f0ebc8284c2b837e432a60cc1bf21591e4e1e78792982b0f64761416580023232013c02702c9048611781208637000418d4b898b1e284238bc2f70e2d29fe3718a7e9177162c548487986fe21e22abc58d15410e661f985570ab212e438688bb07322e22454c8a90ba5304e5b588e698230fac3578d4e981f030c62342ab872210a2153c2ab1ba60a9c77a4c098f6a39f2600c7891fa52a5e1f48a9695372a6c6004c058b32332a601c217045a3bba185c37505d60c2a3e2c3eb0f8930066d08da90552368a5fec3cb18292fde1e5859903192fbe5f7818e925f0984361892f11b528c61c48a30865b10dc1964bf18b1a06fc3b4c3cd06fe1da44494bed837e16345ed8be99fba478a5f2c54717312f7e2da90428fd315442f34187830e16743f44b3d84ea2cf25edc58d18a91046167841097af339c20a4bd38a922d1a506c2cf14192f462c685d284a311b4128846a8ea716bc3a94bcd87ae2de25e4c1cd059a3a82155c6bd157e0aac1548dc8978b06f42e988b9234d2f0674382211d992ef688e818e976b24d449c88491122) (q (ReplayFast.packedGroup 6 0x40946ea90630fba1b540284041801e38fc73380071c4a117472780410056385c1268e33043e2d8c73b90e70012274c72d4041800e3894186883d06de20e47f080071c4a003c71f80211c8e40941268dd510ce39ec1898d8b18b638ca007c0071c4a012c0108e470046088c86c80071c4a088c02580211c8e008c297802b1c2e001c7128223009600847238023001e393c22e8e672286396c73d80730bd6182c0f98041001101ce0108e47086a1fb4244848b1baa00241b28d8a801f001c712822300960084723802320e2001c71282230fd60cdc06d829f0a1a00ac70b88ef001e00248a68e7700a32d8c719400f8096008472380230c16487421a800f0fbe2d22020c29f000e38948a68c7d1c65003e23b85b91bda00847238c1b183e131c217859110fe3f6428f87ed1baa010401e87c90116034c0078daa8083132c0828566805702dc003c0211c8e001c1248d6d0046091c71f8e330486385c10a802b0fbe3f8480981eb0082048c78084db001209c40558e7a805700ac6ea80211c8e001c1248d6d0046091c71f8e330486385c10a907305ce36ac6f68b5f1cb649346c5402b8042391c00382491ada091c71f82430242385a003c02b1ada008472380071baa307472d80511c7e048470b807300ca025c6274073805603da028c02b1ada19bc6f680490042391c0038dd5005a01d43ef8fe110ce39ec29880731b160c4c70b8b2100a2002473390e708ba39dc2578e4e80e70084723848b118a07bc2198e170012136c19181e30d4e1aea015c0211c8e001c6ea802d183a126c70b802b00e638cc6d58d8b1cb60084723848b04ea47cc3fc8899118901ce27a8e771cb601662578072805703b46d5802b00b201ce2308e4e80b337b402780211c8e307424d8e170c2619146328335000e3754223805908d2399a02cc1d122d100ae60e849b1c2e001c6ea866f1c7e008472384691c66399c1148eb6800f19140108c1d1842001c287802b1ada11a402f8c650066118473391d90806074408390c306be006443a8f7f04d615cc2b485750786026c0c98b0f1d4a413a015ce5b0042391c011802b1bda012402c8e17224a39ec30780750fbe3f8421a8489091600240a48d8a80b30af472d802b1bda01240108e470046191403b87df1fc22c840048bd91cfd00ae003850f0c8a01a401584551c9d00ae60e80691676385c3378e3f055a041c0108e471cb6008c0268b2f1b1600dc0394007800e475475e8058800f396c0038d6d08c2393c0bb84f5004f12bc73b40078042391c00390251c2e184c017866f1bda191460e8c21009200ac6d58bcf056e38cc198822b004e01dc3fe8d8b0fbe09c40488037032608c2015c071019a03da003c02b1ada38fc0108e47183a02a4727845d00da05ac7338e5b16760cd41568e17011e38cc9268d8b00f62d7c01b87dd1bda458c024800702a5023e0108e47011e39ec3098d6d1cb636ac023807b0ffa30343ef827109b63f845908009015718b473f40a9805635b40268e3f183a0ab40d6806509ea2cec73b8e170c6a070a015c05f00664764015810708c2006406f80599cb605dc727402b80be47643228c650806307424d8e17006638fc0108e4706d60bd400c84611cb6393c2588dab012238cc6c58229249900860158e6f0042119c6b64057849e0c32015c0a91c2e00846b68e5b08ca399c02c8e4f0c5e00ac02b88fd1c1a07c42588ded1b562d7c719817f1b15015e0548e171cb6016472780571c6502a601580a91cf6140410691bd0656205c09d40a9804235b423280fa80b3008422d8d6c804301647378b2b0056016473780211c2e409471f8c1d007e08bc6f68b351c4a088c025810708c6399c08a8c1b1842307c1808dab00c62d7c0078d8b0116026400e807b207a1ca40e287df0fba143c28887f70daa1fac19a8339066e05b43e581af09e61e7424080a901560f5413083a28603008470b80591cde3074015803f045e37b459a8e25204a38fc1118e331faa32ea117c02b00b239bc2318e670042385c8128e3f028608bc727853b03a21f3c712824312fa0ab611a8e32845f016422c8e6e804301647378b2b057a016473784631cce01340108c6b1c4a08bc6f680790fbe1f748098e0d03e218d473b81ad057e38cc8a68609001108be6358e2500560164737822f0902008401f81070cde01a471f801923a6022c3ef87f71cb605dc5af8e33205e362a117c0b70056016473784631cce00fc22c8e4f041a39ec1178e3f0c32396c22284db048e19bc6f6853b03a20ab415ec22b1c650ab637f8a890fc6236425d854a845f184401091d3060208bc8a04059857a389472d82ad057a389402c8e4f1c661bb459142bd877a0af4038802b18d6385c1908f5114950ef6015820d1cf61dc473384f90f3a0c366358e16855b0ab470b42bd80560c3402c82bc861b19540388e3f1c4a096c59f8e17224a2d8215ec2ad1c9e0a8473b865500e2097427a81ad835a36aa156ce3300b2393c0158c1d0c4e0ab471f82a11cee0c346c5801d23de002490887731cf608348de8713051e1aa415e86d2861b393c5ab82390c5e00ac27e91d700110ab611f8f36854312bc72d40599c66396c02c8e770dc218ac22b8e67005608e403d87770ee20dbc71f8e7b1cfe241419285010d7619643cd86010011016622b8e67005609dc02c8501039d) (ReplayFast.packedGroup 6 0x431a349c6ad0d3a17f2335c2eb06ee1d7a330c7b71fdd18b61e68ed1239d18a61e8818e8c4f17d461d462586f61f4a30fc43b0949186e3e688808c2316342ea8fdd20e9183e4088f748acb159405346098cae0e043c0460787ae132a2f6c78b205517ae1ff83dd04ca1e8c61a432f87b62092045c08b14990b26235864d1205076e3548c0a81cf09941f4840702f62d6417981db16a20b2419780e901ce30bc2b78c4681570f5c05545e387a62de22c3c58f1471159e4f285551c55016639380588a77462c10580691fe114c620281cf0122384a297c6d11659147e1fe838b055d144e2d787fa8a1b16f4286451183da0de41698edc8a1b1b0c06c8c3720162eca27ecfa50d1a0294350839f102a0a0a27cc88915d513ce2aa8e6889df3f6c49b44e583aa3f2226ec59f0c6d05a61328f99068a1af40668bb2821b04340b444cb90ae3f745e944ab85ae0fcc822416980d205a224fcb510591126e25f922a81a70b5c069442f90223dec217449787f612fc06c9224891f221c473892d082a2f443ba8bda86cb0fd4167913906c910be1ec859b1956063c5b280fd004a1fd2215c59b101e24b44ff9266881f1ed414843bd87ea25421dac6610e0d0e8e1c38d4287330f2c0dd814d0b762e921b2c1bb186d0ce620085c30672193a1afc5c302ba06e21aac3c71d750d2e2e184cf0b5205e40d98f7f16b605741da915c8663170c17381b306622d6a19dc5c30c9e10047e590dd06732d7c0da43378b5e133c39c81331a110cc6057815c862b16d435a4313a0ea0b3c810430d89aa055c0948fe8860312fc2e84245848a0b9e07087c685cb0b8420285a903623dfc0aa8575163602a415242e181c246b215ec58d17d2224a156c15101ed0a967fe8c3884ef038413b420d87be10045bd403f87da16bc5a18753007e0834222861f0f190a860f6834a851b1ecc23c42898b421ecc2f1427781ba3ff4139424f8e7220da121c2d7079a12f4121424d8aa2003c85e85e684871b0c48b42418e5613ba0a4c75d0291078e21c81e30e322da48fe867d06aa413211bc7b51ecd08c63d985e6845f17642fe422d879a473a114c68924cd08661ed908883e719ac5e041ef9a8e1ce45f541eb85de3dc4199838922b1079e16f841883c7169461688f5022a24dc6388fb083b30fa405f8fae83a70dec1bb89b083a30f345c88c5481532c6c867809a8117022c05441cf8b8205de0ad81b4805f00bc0bb412788060e2c09341c582f22c9c2c241c39dda0d1c70141af87d206720d6c0e5058d064e14781e482ef07ac3098eb480ab015484b416fa0be1ea20b6c22b1af5059610f8d7682931d4400341058b82433207dc3e5093903ce5c2902681571a2c05540db8b6a12fc82240d3897e1b0c06c8399185502de4658f6c815712fc2c68f7c815329e46c24097814a309c350408f8d120872045ca4d14f21392039c3d720ea1a44472406b8b1a365c6a540658a86410a02fc7c11ce901661bf86dc80af16345b8402d880e3002015c1d916a9008638286710e0d003e2a88fde8013190c0358454800f38cc0158e25001e00246b680211c8e008c016890506de41cc6d58065000e11bc23a865100b1010632582bf218100b60038e6f008200b4733802b1c4a003c0038e6f0042391c8a28e770c9600246b680230c0a19643178e4f00da396c02b80770fbe3f847558d8b01ee01b432582bf030a024422a91b301d5016603b8057809211542948dec805b001c0108009242900ae0038e6f001235b40108e470046181463a4029862a3eda004ce5b1c66002471280071cde18c400780211c8e1bb42788db3005a362a004ce33001e001c73780211c8e307402f80290c5218bc727845f1cb6399c0158057001212240b78e17048221dc31281ce80af001c73780290c5e393c22f8e670c5639dc0038e6f0ee20cea014ce33000e39bc01480418dda396a014c00f0042391c0038e6f1cb613c46c5802908be393c258802d81da36aa014c0211c8e003c0038e6f0052181432c8e5b09e2362c47f8fe11202216c8098e331cce11ac3b887ed1cf637540398e1703a61acc17e803105c20424044816b1d7a100c14f836b221a0b92014c0071cde00847238029005a00bc6c58dd51c2e09048928e7b00ae2dba007c041001e35b2020c00704ee39ba007c0071cde010402c8009001e389402f808b1cee08540038e6f183a3084310803521f238cc0f38877054a0a2411b86511c7e393c0b28331096a2ee415d8daa801f001c0078e6e811738cc10a80071cde30746108239044208b411b8d6d1c4a385c71f8035054a137202cc215000e39bc0108e471c6608e4110822d046e35b47128e171c7e015c6c58969091e36ac27a8e7680af10ac73d80071cde3074610828d09ba39dc1508e4f08be03ea028c79b01e5010670b822d1c6500ae0038e6f0042391c0188033006a362c6ea8e1709c62cf2013c2f5231d003e1108e32800f001c712830d1cb6009c31f8e77001e01646b64027801e35b472d802b08c2393c30d86671cfe1bf4013402b801e35b400380571c49003e0038e2500a2003c71f80211c8e001c7128041011e375404b8e17049a00ac02588010c16022a04bc04b0c260864400408f801e38fc0038e25204a0c32045d0e7001100ae0038e250056014610f8e32805739dc0078e3f000e3894025802b1c2e)))) (q (q (ReplayFast.packedGroup 6 0x57400d80871ace18842948e530e26169c267843f0b0a46fc23f8673006e022a294c50f0a5614a40038e4b0c6648a2310c21523162542266c4bd09990d960dd836481a706fc069439987f20e620f7c3e703dd064e31081929147162c45146eb8976274a36fc6eb0dbd0ee601c83b895db150c5bb449b8b6a126a10cc3fd0431073e20281ce83cf0e0c0f3485b878e216a418c3f510611c761f5871c946309941a243ab880628c218dcc3504ca0ffc1d583dd063524be168892e800b0dfc0024ad587922ed2561c3cb17ad2afe1fa8ba491ab06f446a4a5787e60fd452b45dd87920f1c1e58999137a17744ab448f891e30da454c58d11512ab606c91e091530f344544aa38cfa096204ac09513c52a462c783cb115128be1f391b50f51025625d8094943719948ec4a13897e12ec56a4a0d92ae268e35089988e131a2480745dd8b8e02fc38486a70bb9025604a89ac8bbb17743a94095812a26762c589e2812b276404a896f01b230aa02bc68900ad20261e484aa89cb0f8c7e484e50c1d13be1fd885689cb07541c944d587e6255c4f18a0d13310a6e1678994812b02544f141d1945e42845764095812a276426a829b03a213942da8ac30c222a8a0e8c4d513b2025414d858b214204bc8d984e51356268c4cd81d1133913962c58a9085370a6c277858b0b6a228c4748f7b09ca286c83a8a1289cb162c2da88a311d22044556429b853626b2181c4e511d10a6e1f9858b0b6a228c4fe895711d223cc1e688111ef622448228f6b2292403c62a841505a6045404e867d0e320c0c4c2829b13790d7e1b9860e812b02541af47eb87e61faa1afc9e313b213541af858b09de16d445188e910222022556c6a1154520264c386a112851fae1678d0089df26645ce895686bf276426a84ef135a1a9c2c585b5114623a440883eb07e6255c1e58f6b2292411408a809d05a60a5c14c898503ae0edc1d8826706be05748c782e689df26b42c585b512ae1fac4fd44cd8d86071634681c482031e0c0b884770b6a162c27788a311ce23a443d88111ef6146c655889311ea028c08081250e3620242664a918b8627f4548830d01c2037449d82a5074a02e45ff4a91825e46cc3a583131513272c4de89eb13321cb417583e9017e44fc7084a7ba00e352a53cc3c9170513564ec81bf12de29742e391b3012a04bc0e9838f0f763c9204ac5c709aa025252ec9d9149b07044ab4313879a0c4a525c5391fba1bfa394c3d706970b4448b430d8b52170c1a580b916b504be2e1830d025e02e405782e702ba06ca097c5c3061a04bc122815d05ce1ca2198c3d91fd622da097c3e5025e065a0e2c2d10de502562e18789216616bc7e591c3012a071419844d58b8605e43dd90a70b5e0fb47e590dd23860cc4094909d038a135404a87c68e533dfc1d8872916b507a660b8752807b07a401e80390ea528de39c850a85f70bec689478b9f7e1e2c81d8b128c1f3dec3074a2396223d32119c2331d41087e7158e1f043e35a2110ce551c3a0884714460f9c0a183a478c8d11ae5010e09d80428427084c824800c8f9f1b0c3e746998472087c777422b847208ac76b40b591e2099411f81fb20322d5405a8f970d310a9e1538abe8d8f389c6f786c71ca1219e21d846e8eab1d543ab8866913b22746b349ff9522274e2da8dbc8bdb0ff42f647a79fc61e9c2d391b08f4309941ee85e90c1a1bec11f82948b631e8434e85b0935f1aa4851431b86360a4a433c35310cd25a62b4910892a3359c714821f1c39242620091b30722108247fc2990e0209a493444718a9e11c2477c95713fa3ea44de47cd8b4e133c8df8503020e1e6c3e64471a092113c32f847091cb1144037444588da11cc01d86630889009e0ac802682eb38a46d28e1d0006392c0ba8e428437163c2c48a3683e707cc74a8ee104363c12462ce5f1c3e088471548a59dce3c4410d8ea0913309941ee8e891fa1089672a8e37044a3872440cefd0dbe3d043718f448dbf1b7c3748f4290ff05f48064487890e0a5a43ec1d517f63e8243bc58d0b162782010c70500421b5a43ac2990c420a4a433cc3d0bf9216e1e983d11451215e06c87ca907b304c7b648398cb61c122bfc3e30afd20ce096892688831cec220483187e229722adc55b17a520562d5911e9003045469e47ff8a9222a2277c8350a9213ba3fec58d14851fee69484371a791fe62c78589144500b6132802c8fef100c3fac38f03a63902316c8e911e6224431647ed82fa34123f5c3cb0955123e7bb83cd091d1f4e1fa8f268f9f16d45d947cd85320a5c01e909885630ac470f47cb8b6e43123e4c1d3071e38da3e3cdb70f191e2e33b809908fd074e3c581d3137d1e2e0e9878a8f4707547b7478b86fe26ba3c2c38305a610623afc2ef06e11d2e4e583751379110622091ec8e5315b404d44d5802e13542d8471d8d4e3eba389c54913d515762c4855c8e230bd4600470995f21e3435387be8abb162c57741d186ea1cb40e844938a9213042c587250d1238544998935126e232445788cb0ba215742ad849322f22d1237fc5b5097644b20b6c16d1d15003600a800d02791b4600b810921fd0ee68ce83b90f191b164f28b048d73279472946b596a21c0a2f7c407169d043608682c289e7279427944c982321f442f7871d09921d2c3c2400b82a6435400546b38d86) (ReplayFast.packedGroup 6 0x1c722eec3c91f4a0e7c32e4487811203e2058c0b112dd106e2e38f8e877330d41ee8265063621d47e8848707221ac411f8671155502c605881bf13b2016c2ee841b0b6e162c2f68dcd1f9602744cc89fb09821a341dc88ad16590ee64fd8dcd133223a448985d1203a1c4c4c2851f077118461938bd88bdb23c405845dd816206fc4ec805b07fe106c05885c70cc223c220dc0b1037e016c20d8d5b13b1106e05881bf13b212ec02d85dd016216dc478841b0d4626644fe871311bd106e1ef858b081a147c57d85ed083626ec34d898288371a4446f90750a9224d445780030c22073420d89b48c23436c20dc41b165917b64cb8989232624dc46585d1020223943e745dd816206fc02d89d9016a23c20efcb1b03d102c60ef80b10b6e162c02d89d913f613045228c2b11d223cc06688111ef622443848a7513fa2664631826513960d544de85dd12ae02fc7d0883b1309177646a914905bf0b7c04e8fa1130915c64ca86a112a5077e05885b713f6130452288e9102222b40ef89990c221a8434689fd12ae3f2c25cc09d1659077e02d85b713f629144748f7b1022239c45a84c10b16171c3e68957045227f40ef89cb07f21f2c06685e91f7e18342f4864b04ca0f741ff8b130d26027431489bd0ae2350a0efc78904ca0f741ff8c63019a038c062847709720f0c2f686bd05ea077c55540b180b628242db80b113b2228c2ee83f511ce23cc7bb8891120e06a48e78ebb028603341b9838313963cc44c240b1941216dc02d89d9114627f41fa88e711d223cc1e68f771ef622448e78ebb035241d41b983831396033405889989413016c6ad85b7114627f44748f7b20ea26641ee80b51bca255a0fec6cb03f927fe201908890731b2c41c48e581c608140b0808111c9269e098812b12a3037c07180188d3f07ec16341eb8f1205e41f6840305de0f0c1358d310b5e081c102911f236a07a460b869f03d5221620182c7237608147fe41df840e077a276c3f109d9220e1c98a471c810ee67e583ff055e0cdc1c883b907fe0abc3e7917f00fe038c16382c3246609b436647d7922a40723e6c3ff0a273fbc6e687b6816b09943e6851307fe0abc7f783df03b202d437d8aaa8f9f0f7c829909d16351f3605f831a8d470ffc15783df105e414c84e839116622c6a1a6cc2f0ae219f43568045176e0bcc7ce80e306990cee26088de806303d407b80310195084e1fb892e841b479c2e84095a3ce13da045c4c10d46212c879405b93c626b410980950116016c32780cd13f6170c10689eb067627f409789bd0d8629ec375405b842627ec260896f0b6e022c02d8dcd13321ca6168826107f611dc36191848dff266436187288d47162c465888522c1071686e878907be05e41fe821910fe3fca045c2130116025435188f113f61b0c2da864f019a2ecc45a89110fae23b420085c3036a055c17384c119120f842c585d1038a15044cc8f831f3a1c4c21f87cc8d4723c432780cd13fa255c4fd8229125a22d43e74213842626b2153c945037a257a109c0950d463cd404a86a30f62022c367842907fa23c48598af921ba3f2c6678695015e080c8d88213001a1b5c07582a68d47025435189a700b71a8c02d809512a226644fe896f1396098483a83d70f0605cc1fd89371272220c46582eb137a20bc37f89ea92a3147c206899913fa26144a889bc934f10042e181b502ae322467183df025e0b9c58d8aa51211254613082cd039a01ca351c05b133227f44ab852fa0ea1a44052852e855306f44b7405b812a0aa435180bf246a42844a88c85025203e407a805b21322a5c7d09125064227f44f589cb130a1c9425d837d1e41254685082710b1627f44de89cb06ee2a22154c09501160aa4478c96f11df06f44ab46a3817e48d485091b3081a147c006851304ce03ac07a465d8d4202946754285850a1c1a289c3df017e2a5c7399234840742cc34f8513007a2be434a904907be3fbc1fe84291f9642741c88b1b0cba080c03f82568c431b0c72c408b8116278a20dc09d20a5022e25d808a850b0a1401042a98802170c3278c89036a03740ab815d1f3a47d20cac0dd118d04062a489908117065404580950b8e040454986a312dd0406351819501160254154850f127a04044b642a98c9e033420d422188d225420cac9ad012a1a8c11085410c4225bc20085c30c9e03740da8e5d02ba021c38980f9099e065447886fd055118868d9896e8443025404586a30b16175c4748f7b04421884097896e8c430f7c52c84010b86193c48480dd036a022485c815c8443025404586a315de175c4748f7b11de0f6c1108f3f134e153c5398a09106a29a2110c5d711ce22d447486210802193c7b980cd23160aa411086bd13fd18867bd8a73141220d43108a6895df175c4748f7b0b1646cc2068a588d4726b42c584ee83bb1a8c0ee4a5994b229ca110c2a90dfa0882477c5d711d23dec4774a5991262962552c08501f10ac66d382b11cc50aa67148e59055238724e9c99520ea27e214bc6890d1a265a0efcf9d0d260a6414b82692132077c2fe467394421a84552408b8976022c72e441b8b1619cc473841a8ce722d42da89fb0c672ecc295c6c31359022e045852b11ce16d445146218a9e394a295cf770a5326b461b896e811702543d886d30f1205ec20085c31cb2193c0da91b301ba)) (q (ReplayFast.packedGroup 6 0x33440988c906fe44ac4c281fd20fe27ca0fec1fd10d62dcc4f589cb23460d1436483a920dd05d63d7907513f9003600689fd0d22165c3a2896f07ea168c5b882d90ed226144de80ad9662025e1f28b5d02522c6c0ce400d8f5e42cc34a90cd0b7e43747e58af907da3b2427d85a3107200fc0a080ad001a115471a82d9000e437400687f50d8e100c0fc8174807f1684517402193c600844d6899905062762010c9f7008a008408289fc804327dc02289e305be27f42d087af00420b8c01f89ad05920f9c7f1867d12ae025c4cc403f936226244cd894507ea2e6a010c7af0b4213ec859802121ba3f2c01f8695145e04a458d865b0102114c23742df93fa0bf401082df05c725844ad893d173a257216fc2df06fe276216fc2df133e261c1de894285bf1354164c98d12921a845b5880e80431ebc27d83ed21662be413190dd23621a54057800d0dae26b4075802114362a6a160c0a5192109f60e680a504fa1a8205fc12f017d0a0e2cb82de82230434600404593ee011408889fb02de1ecc286416f8f6622f2088c045022205bc4fd41758b4243747e591c3015e311c1ca813c82df27644f1899902de0b740ba84fd12861fac446825b922a13320bac16f0d1a3f2c04e8c45135905be4ec816f13c617bc1f6878921ba3f2c0ba809d02f226644b7868d14ea221c4448f77108a0a0c140825f049a27cc5b989cb080627fc43f89bd16360734112cb31130905be4f1816f02eb0b744cc416f933213f44ab411193f627640b7811113c626b44c286570f0a223448a8f1482df27ec4f1811113b23acc0448957135a16641e582d707e6105c4448811177904464fd8eb313c601140b785a10e8a093408886ad02ea199c91f90610c82190c73680070806059c25e8de91c9614744f9417581122cc407b80f9018a2ec47ce861b0eba059c00384bd1ace1f246f48e4b03aa47441714111849a168411285db0aa609943e58a6504b60b243cd878907d61c440ba845f01ee03e40719155013a02ec53b811115e645f41f7893f12ee2c5c602417584ca1f2c532825b05921a74138878908de021c040811108061d740ba82c101be0aec2d880190ca6135c34942c1897a2a320bac6cd0582192c07a8a77097a05d2088c26507d61e2460086211ff2037c2d88111003118867df878b0b0a044426c42c9897a38a472a86e91cad096e0448b3104b611ba112ca6504ca0fac2d087890f9a1c4411287cb05921e6c47c42c987d61eb46a38dba844b11ac48182c90c9219447ff84030c423bdc11286ed0dca39aa3e6c089166211cc12dc0f9238a3e7412d8bc70c360e3a356c3eb0d5a185c3d647cb87d631645a1887480570fac356802a8e230e544ff83928c4325dc4ba837b1745186e13284030e2105be0b7850d8da614ac73c416f808a16840b78e351cba1b943768e790c7e39c20b7c26518460fac7f1869d0f521e2434991b50fee05ba27fc38313090df68ff8474811f26fc1be8976808b27dc4f1808f13f627f402286b709da0a743f7809d022a0f7c344859713320f5c83a8935109243cc4d683ff212238bc1b982db130a147c7b989cb1e9226f2276c9990a6a255a241c98b03da25c2147cb7d12dd01164f189fb13fa01144d686d3097a1882022ceb3186a0dcc13283ff0d1201141ee895707b208a46208933013a21947e8831b052626f40e5828f0e4e3eea225c0fd10150fc61b9822c85bf0b3c1f98b8e811f023c4fb89d913c627ec4fe83cd16ca24e444884ff135a0b7c1fa874512dd0b7e2cb91eb1d662662047c08f13ee27644f1895713f627f41148535125a24e44cc8f77112213fc4d6874512de0fd45a58985146203345d5408f93c6023c4fb89d912ae272c4fd89fd07e216643448b710e8a0b5c4d6408f93c625bc04789cb13fa165c1fc89d912ae27ec27686890a1a26645b88c41135a099416f408f93b2255c4fd89fd10621d2c04744118ea2248a145c4490896186a0e2c5af1f96373405c82e10d6202bc0e2828b0126311c3e342038f62080a0d9c7891b9a06ca1f4c3db112d0b9602d8af0854b3de41e483f3082102e617082e501ba24ec1528ffd074e02e458d815b1de106be4968483126503be1358030817f0fa405f81af01dd15be1c48c9489e70b5c50a41ef87ee0d22099c2ef02662e5467e838903dd13be2e384f2832f12ec27740ef990a137c0cb856902520b9c07743a181ca14dc1708b970ad215d40aa80a9188d06be05f83e9190a06bc0cb82e10ade04a484c8b8683ff02fc1c481d51f422c7c1338c1700fe07fc7c04307878e0b640e68d5707420c1a09ed0af1f0e04f23d0c5c715251bee3eb88ec8d630394330451387fa144a2f4c0e508020f741328c350bd2183434d8fbf1f7a484411f8b548bd71e240d9cfcb238617ac057815b172d03be0d9815101dd19862028f7f036215a433046a381ca14dc5cb85690cc20ab4801469b81ca345c5cb466185c20b940aa8b1b121e03bc01981988cbb017407b45eb9f9602bc86e83ed0b5e05e420282e116363ff462386d10d2a1f1a108cb970a6e15dc072840702f63e0c61a860d1ff217ac3d080690d960842215c887085634022eec58d23d5016e02d89e284ff073413f43678d1a0b742ee421984320adc1b340b18df6447a02dc0b10b8614dc02d44ed8d4214d44088b0b15a6222427645ed9f3a) (q (ReplayFast.packedGroup 6 0x255c4d689fd097a0f64361834a807f00144fb89e3007e02b42cb878f13f6255c4cc82970452029429140ad93f625bc4f9899913fa16ec0b784bd0e5226b201fc29d051e02744f189fb13e626642dd868d097a1ca44d6816f13fa41d42cb8522800b27644f189f7001a00fc0568005010717043a0400593ee0034002803f02ea020c4f580ad02ea14e449c889123660f343a289cb135a0dec82d82d3130a15440448665090e111423a88d10f3a472a041ceb300e7165c3c189f312ae27ac26385b902e2218441a403f800a27dc006803f0e8a26b401f8073020a27f44cc869120ea24d44248fc3014a255a039c745135a0414039882f0172074c4cc831313f901ce4cc89eb13fa098416785910e4a1a44189879900e613fa01fc03f010501ce04e8486807f01cc4d68999007e27f483a85a301fe003c4f940ff926a22bc49686910b2e1e0c4b783f502e611dc12189eb105e26f402c82d9130a121c2a980890cca027424a8474807f168c3d790cd09f60fb486e90b315f216fc4f581150d2a1c644f9859110723e6c01f8141119a26f407f87db0616272a039c5a313320984167825b13fa01cc0848313039626f41b9837b09fe025c4e5807f0595096e3d790cd09f63f2c86e90b315f216fc4f5809d022a19f438c89f30b223f0c7cd88b1109509665bf89348213165c1f98058800b278c4ec89fb000a27dc00681090e8a0964369825b049a27ca12dc50f0eba26b44e586c305ae1d4478d42598e8a26b475984051c26255c1e582e10b8206d40aa8f9d01ba006455284ff0d860b5c82d888d130a245425e84f6848716e48cc4225822a044a084c9d9015b3acc041c957037625ba002c9f7000a020c3a280ad13aa26a414d87451352277c3c789d307e6277c4ca86910b2e24d44248fc304b247ea056c9f7000a1d1404180ad139a2634112899e815b278c4fb8005010626641e68b65126a24543a284cd1359020e4fd89e313b2020c3468998810727f43a2899905ba26b41f986c3015a042486380cd1c2610140414109909e244426640ad9f9602741e4827d1359020e1e48957139602941bd82df21e5001604189f7001a00144ef89cd131e258c34582dd03760fd44a585a3162a26cc1f2882f012e098c4ed809d0b2614e4392879915aa097c130838306f626844bc89c101c60d12002c08313ee0034121825b132a25ac16489a90f1e27541e683f520ea24e444885bd125a3ddc2d181730b2e02b486484130a820b644c08b31012e26e40848485000a271c3a382e9080607e41b881430356033407a82c316360ea45c9425b93b2020c3c78297001a165c35b870904b624d4457828112b624f4052881a850306ec4a082dd097a3bfa12dc08313ee25bc3c786b7052e26641fa82dd0f1e43242cb8709126a22bc02c855304b60f94131809d1035096e3c786bb136a12f43928f4684870a6c14f8597048627544ca896b0592295c348825980b2403c4dc893507ca212412c82628487090c4c68225a0ea096c49a408393c6003404189f6815b0dfc1c189b9015a2602041c2c113fa25bc4fd89d913320fd40dd8957135a3f2c057809d21ba0f2434682dd0b4212f411289bd105e025c4f58591103622cc4568891109a244c20982810dee0dcc27f81cb0caa020a112c11507921a3416e837f108e104c395888913d621144318ffd060e0892160c2c113c50a6e171829b13a90b8e16b82d113190b7e92d8a78859327540dd8952858327ec4ec899912de27f434683c90376255c7e5809d04fb43cc4228913099904f61c090ea82130fd40b982eb000903fe86e91c308063fcc857813d021246841b84045897a16f4394400d808a27dc00680ff04fa1ed46f1427d84fa278a141c7b51f0509f675983dd1b361ed47c18f670762255c29489fd0b3220741ec88111ef6063c04e8dff053103fe00689f7008a278c07f840f02de1ed441283db13fa26644ab89bd0d220b0207fc0ff13c509561c58e6481ff03fc732827d071a095414789bd12de272c4ab866b0c6e16744f5427d933226b44c289cb059a07b45dd8e1b00e2462c07b4255834239943da838d04aa255c4cc8d790a5109562d189bd13961794385821d8b7e27ca07fc7b50e9239941c583fd0f223fbc21383c501fe179c2a986bb04aa087429a898884ab251410ec727181103fe4d58997130626ec4aa8261059a09f2010c99913fa26f44ab87c313d500364fb8045001a008407f89d883fb3ecc11641759b3627f207fcd9b0e8a3acc07f89fc824b05d41e087a281ff25bc4ab83f51e5226f41f180ff1bca095444484ff045903fe4ab89cb1bca13e2010c9e300422762051c3d90f2900864fb8045001a00846cd89fd1d66255c4d683f30146027427f8c0481470fcc79489bd09fe0f8c7948171079a1e0c6c9821d1586301420a867d0e36028c44482991022139412f8bf7066a1fcc07f82ed100e04920bacc4b02ea19f41b9821c82eb07547d0887d086e2c7a010ceb31b3626b44fe895707e63ca41e689bd07c607547e4888915d610544e5837305de0cb4592400d93ee011401089e313b22664006895702ea14d44fe417592ae1a8440c893902ea203c7bb874512de0fd42d085bd0352033414181fd13790a0e1f387a91fc61cdc3988b51236e1c1432282c683fb1a844078f770e8a25bc1fa8819127205d42d085bd0352) (ReplayFast.packedGroup 6 0x3ba2100c3db080210841b9840d139608044f587130e4a45ec3a889f30b86193c0da8c8901ba055c58e82a501f108062008f73130a10344e581ed03b626641668edf0b9e3b842a789f30eba2f2a055c9fd0b8e27ec3db82d51f0602ac4cc414988023dcc4c289fd0b6a171c10084cb13d610344e5853b03da386c166899903b6016c0a489f284030f6c20087b70da6109473c83870d8614ec54f8ca715a1076e06181da8117022c4de41dd8b6a0f2c0e0858f0719022e04589ac83a312fc51941b98a8e253a06dc2d705a6260205fc6a1132502ee2a0854713ca078c4f8408b817e02ec06d808b1b9a0fba045c0bf0176022a06dc0bf07ae02ee05f80db1b9a02ec4ab915300b627946e683f3038227cc2d98a9106f613fc0ea89ca8177036c05f86a70176454c6e683e70b8e030c2d58837181e354461f84a7189607743988201062e0c8c1d882690af617f40dc865b0aaa23fc77b82d30d4e030c625898481b702fc2e380db00b607444cc895713e60b3c2f5882f0a8e1d744e585551aa50c0e25d85d083a307041de40db817e465c3528957017e351c1f9858f03820f2c4cc8713059e2f7a05fc0bf03a20f8c06d830313c6255c4fe89fb105e124c4f5430383020fba06dc0bf03a2205c4ab80bf01b5074621680fb01b6104c20a40bf8816171c3dd8437017e12440e8895700b60fcc0e0848505a627cc4fe89850606478a242c3cb0382016c242449187c6111635492311aa21c1c1349120886f10dc216c42d12ae20bc4f189fd149627aa216c181038210b427689e2886f03ec50b843712ae11140e0858f07e6121620b888f1196478c4f9443792ae285c21b8445859e266221bc5b507e6070420b888f11962f4c4f587fb13f9105620a8954885b27845ce8996882b2504055895288270b3c279440f81c20b9c58e861e87df0fcc02d89e313e6255c4fd858b098216cc0e083cb05ae4112106c20d0de5022e06d83d700b6278c4cc895713f627cc1e4882f0d1a3f2c4f5809d0a86022a1ebc0db0783465c4ab40db8382036a1dec9e3173a26621dcc6c31615036e1e5858f07e627ec16b80da871b12fc255437187ce1ce46da88dc81571b0c055434b8c1e23a2198c3c9132d0cb62c78b88861f0bac1fb8ffb09510c1e06080f485db2ea4438855e85c70f7c57d42df9a961cb408f830e8597166c8f542c981a2013c21742c184ee0c32152c08701020062150c3eb01861abc7d78d5104ce0a5607c80f5010203aa0dcc17b180206e4133815c8373044c17381b884034494827910b052902ee05d8ba683bf191c2fe40c58f12318c40680e30189075635387a304d20ec48a986a7189607541c480bb0afe2fec82791b5040215ba0b0c16102b2077a147c3e718850a262d387a50e061cd43978b50850b037c8dd42838eca3a7a131c40505c2098c0d842818a4a1fb212dc6570702096a13ecead0cde06b2136c0cb0485098e0aa8b1d01e9097e395811f1d823f3c8c4425b9df20bfc7464243811203c20e4c7391a5104761368fc082330474264400b8232002a0e3c6ab102900f61f685af21ee00f20c1c863111229e20bac2a5186d050632b901d09661bc2091c7bf2166210c57c41098d821afc38f410586f60e6201fc7810a321de2010c51f1309003649e814d128d001600289f7007e00343da87e8801b27dc01f8005021218dc2ce8b7d0f6a0034200842707b604ec20581a1038e20ac461810505061b6435d802113c226cc4ed894b09861c9c08f8de0821327dc002803f024604244f141238f6a10a41b982371bc627cc4b789ad07fa03644e5814d0ea23cec84982eb103e26f4436876305422612084c9f7000a00fc09187b50bce0424207882507b6154c010410993ee001401f814102461ed42f385530f6a04220a0c00d13ee001401f81230f6a10a41b985e7081606043f7828f1fde07244f98999135a0a141fe882701b2409423181670eba272c8098f3b029a1d441758df91bfa37dc16686131b8504264d689fd13320084348876302120b344c241238f6a10a41b98d5b1b361e444d6899913e625bc1fe80d902ce1d744e58f3b029a1d441758df9137a0b343b18984815b045442e407387b20f5c4a0403f807e001420589f7001a01cc0d081c7104e20a480987e113f6278c5d68b1901ba48840ae874516fa02b41388957135a1b4c4fe8477097a1b0c34483d90922245c16a8985024602140eb807b1ae902b65d687450d6e0a5c4cc89ad0da61b0c1688f1280e702b41ee8eb312ae278c4fd896f0b3205044fe868907b201cc45b8175186a09941b98b65126624d443288af103602740c1831b052626f40e5916c82eb16f44d680d90c6505062df8551051102b64fd89e3028227f44cc859707ae2d9449a88af015a0274052829d12ad05060b7896f133201144d641098b2e27ac4cc89ad12ae1c94130908e81ff0f4c1ec8944815b0a5c40d40739ef608a201fc00513ee00fc759895713e627ec4f185b900e62c643a28bad019a27f4198863280e727cc4f189fb1d66255c2dc84bd08ee16640b880ad13fa1e0c3448073045212444968935085a22d443d88af098a206c04e859d0aa603d407c8505019a00cc044863311320e8c1dc40ad92de27cc4fd816f0f2226b436983fd0d86059c4e5875d029a1d44703403f800a27dc01f89e3175a1d145be89fb1332))))) (q (q (q (ReplayFast.packedGroup 6 0xf345b9814d12ae20741af8abe80cb26b402b806513b2022c4b780d3012a27f42a380d30b8e033c1b8899c81a716cc06983cd099627aa069c9fd0a1e2794067858913d5033e1f985b30ba62e64479814d1122272c3f58785133226140ff81d4812b0f342c6878309b605cc1f985b30a8e2fb48f188a9071a30645cc871911d20dcc1c182cf054603540a388110fe6202c1748c0712822c9449f406580ae16cc28789ad0116033c0ed81dd07e6019404a80d312a627e445f812881a70fcc2d982d70a8e0e341968954812b0fcc2d9893d12da151c094406583ba0fcc417806501a627e412789e70a860e345cc80db029a07fc568406587e616cc04a896b12da259416b83cd00c907764ea8961092e275a067c057135a022c0ed821b0536033c1f98a17082e221c4448f771ef630dc0ee896a819f143c2e3894912c227544c689d70a6a033c4e6854103c6273a10dc29b04360fec2d9850f044e0cc44178318866316cc2c4854320860e34198431993d2279c2ee8990844f171c4ea898d13ae48ac260858d044e273449b88051196273c2e9421b92c2256c4b5896d07e617720edc0570a1e028e2e387bf0145015e02b89f2814723742774057845e015c05181bd00b63f5c4ab40a3935a015c117805b1fae076c8f2821b099e169418c854113fa163461b89570146207218cc3fb13fa1634556421b8e26086c1ea41db935a076c0f4c49713f5076e02d8fd701b2016c0ed89fd00b6072438941db87f6076c8f081c90435076e2db81a91eee239c8f085d70b1e12fc51f41499eda23a440888010319015e0a489ad0116015c0ed858b12ce06fc0cb41db8292274202bc14900ae27720cfc3d90b6e47845cc85d311720ec20a4c05700b504a654883730695015e0a4822f00ae26b404584250252067c0f4819f037e0fec2db848f14720d940ed8ab283d30cdc0df83fb0b6e123c1fd831915ed067e0df83fb0b8e20143628aad0b1a162457b41298b8e0dc409482a1037e086c204412987ce16ac352819f0182155409484a708fa11ec15281e9102a114c32d8472884b052457042b384c20b341594149845e052407d8413837a06fc515414993b208bc02b89ad0116171c0a487bb092210dc212842d099e1694209842f186d10de2e387bb07ca20bc2228424885f150440e8f77110e1fac4a080a3132d10b62c6858f12a9109621284098812104a212c58d0b1227a2204cc371eee221c3f581008293171c1b8814904361c4c20943d795ba162418cc549155908be045896e82c334a421c8733235208ba0a4c17907ce33bc2d586a5054203040cf8c3f094e0c642bd847d08f605240f48815081211443ab81610a7d0cde2c68586849f16342c48afe83bb24f44ad88db12d902562c6858914cd015e045805703ba06fc04a896683bb274404ac4150f0d015e0ee8b07135a022c19b805703ba034c56f80951449033e2c783fb0b6e2e648f085d3009e033c4748f7b049d07764d6805701160cdc0ee83d70833034c4fd43d7935a0fec2db83d715c6289c2c683d909962b643fd8a1310ad0f5e4d68095092e28a2127c8db085d077602b808b135a0cdc0ee83d7049e016c2a481c91601093e20c824f01b228b42c58c188833163c209c0d91831093e61b80d91eee306444385890fd628cc1278a1487af034c4d641dd83ba27521eac3fb155907764d6805701160cdc4a480958b1e20f202bc08b135a0cdc02b8a0514d6077452f4057811626b419b809514c629c41f982d707ae0f540ee805687ab150416b83f307aa133c2098bfd022a249a209ca070b6a12fc2c683cd0955015e5008057140d0f5e16b83f303ba281c2da890a812b022c4d6833701290f562a481dd1405025602d83d50186093c35790e3189602544b581dd1279025653087f9234a0f5c52485d30d8602521eac05b082625841ea888f1196072487185d7077b12fc4b54337884a16dc19b841501f627744f789d1148a0b5c479889108321e141bd897d03fe271219bc425066e16dc1de842d13ba264c4f7858b09822022216c3fb0b6e20144f280d315622bd4167858920860f244c943bd954e215456f4337866e0fec2db805b100a034c61b8f77053610b219bc33707f6016c4028adb21762ab219bc337077a10dc16782d702022abc06c8589183110de19b83fb0b6e034c5b5842d910e239c6808101168e2aba1dec3370b6e42ec2168c13077910b65b588e7097e175a212c967082b03ec02d441388260b5c1678a52882729841688a5087af12fc53043d587e634044ad43bd97a62b621a5c3e306962f421d8c04f08960632005c3d5234e027c0c6802500150e6e07d8930845f1a5c117438d8b1a246a045c08b13590ce616886b2862f17e471e408b811626f2169cc6d01e108062c18834825f23a42d288111ef632ac28d88f524ce045404e87190cfa129c2bd85a50872142a055c57113bd022e04580ab12ae2764417812f1fae27ac4f989e30aba12ec100839b13f909a641784ee833b016c2d6900306720672055c58f011602ac4ec82019e6a10047b985b5130a27ec16a86570d8612fc37a89191196174438985470e7227cc694805a8157022c05589d8815b16945d78439181615ec056850a83db20d44e141498b0233d2055c4011ee627f44c283d9029202ac20689cb0a7607b4100805b13c627cc3ae84bb0ea2) (ReplayFast.packedGroup 6 0x2cc013846308ba39247288023095e2d9c73c82bf1c4d009e73882f1184630940a1918f004e095c12e82bb056e44c2013c321065639043b98e7c80230bf403280f7019a03e40408d6f1cd2026c0ee8011065e38d472e8c2301f6014c2e3814f004e155426d85a50872134c0968e491bae142c39d802f03ca39040908e18804f02747348027022a062c738845d1d5a39442578e78831708e4376919f0316283a0a7c3931106390411a85571832053c8f0418b8b1e46ac0c5414f87f229f2059c14f077a2e641fc84bf15a102062e381c701020bf4032809b00a607440b38e2d03b9026e13580df08fa02cc04d41dd854a03dc07c80e3163907462e381dd01031c4c2e38081038f10343df40818102171c17e80650f7e3184003856715322ad416d8b06829f163c2c481d08103171c7da87bf0f6e071c2d582fd00ca103463080fb00a602047569173247e199c163844f019a053c0f6846908ce03b48b884a283db03e404e894d03da163c2c48a0b03a222720f6c5b70ba64784474839707f220440c78a20829f29c425f8e530442293a040c2fd00ca071c2068c6107fe0f6c0f6828501020edc17883af0fe20a9422780e310ce2fca040c2fd00ca014c0e381ed0b5603ec0408be7029e0adc0fd414f81ee3194163408183da053c2db844f03fe021c04091c7078607ec15b80f5013a08242c7858903a22a32104c5d311d2204454684bf1572469c52041ff889e03dc07c847308de07fc0718b1d09320a04329414f949e053c0b58a7114ca12fc1e182b7151907fe10480f710ce0adc8e383c283db07b40fdc14f130907b615f82b918d203da0a7ce0b029e2bca0e3c5f10be6071a0f5c5d90d9907760e487b6836b46540da407f914a2a1c60188a480df01fc0fd806e83ab163c2c5894a8387376c47441b58b4a0c441908193161a0cfc28541ad86ce264a077c98f13c2236c4a540e99ffe453a073c0e70456328a073cf11046635fa02ecc9d0d32405c788405380a6075428782fd00ca017400380e505c220e46d68e5d08aa12c472840078a1e1d7484f80068163143c3ae909f0b8e15544f28f5680d320e434b83b50d69017617e806501ca0bf4032817b00ba171c20690a7101a014c07480690f760f9c07789fe80d30f940bd840705de34c407387bb0b5e07ac16386cb016101760ea850f05fa019420385c7035a20bc2aa89e501ca06c429b8bbf0ad2311c598806900ba087c4c241ad85fa019407480e505fa01940ea850f080e3dfc0d88577021a2efc62e803081d303a42e381ad081a06d20d6c0e90b8e06b40dac3710f7506b617e806501d2014c3d880e503aa143c41785a505fa01942d984071efe06c42b9857501ee054421c8927175e142c2a0867d0e3206b445087fd0ba506b64748f7b1c2a27f2074c2fd00ca03940ea850f13ca171c2aa82fd00ca101c0d880f71b4e03a425984b100ba398c8428e4c826b24fc4bc86a112e1014e17e806501ca2104029407387123cc2029c07300a60754287826880e70bf403280e500e500be61282fd063e1c4419182b71c32389c10b802e80e70bf40328407036206b409a805303aa16cc28782fd00ca101c0bd8c2509de070c0398265101a1a6a039c1b500e627f20e1c5370aea101c21c904d04c625a407b8a7707261a6c0a88b1e836b21dc4fa85d511d220447bd80ab13fa2d9424d898e835b070c09ac05305fa07b403240538b8e1efc02982fd18c20192029c2fd00ca039402940e98b8e04d2029c5c70f7e0f6c3db80531f6a075428782fd00ca101c0bd80e9070e3fc40868d3118ba06b46a38327224e18720d6c5c703aa143c02989f5026b155435c40e98b8e07fc3df40538b8e1efc17e806518c20bf4032817b0b8e3ed402981ad0432101c07485a51c5a2fe409a8443036a15cc51b87b681d3075428789e50b8e155417e8065035a03a4029875d1bd6159c003851d1c9a45548428bb1118a387c7318e5f068e29fa0d6cff100a70bf403280e507b6075428782fd00ca101c2e38f7301f6076c20687b7069e043402987391a8e461c156833280a70bf4032840703aa143c206810d069e3dcc34d8d4304fa07742e3855513ca159c8278e4d1786369c02981ad057212d473141ad9cbe101c7b983db08160a7c0d68e1f118a3ef48b581e50dd20ccc6dc8e6083ff0bf403283db1af904361db810c83db0f6c203842683c7016c4f941d583aa27ca0eec0e5080e45540d682c31f7e3ef432489ec83b70394203817b04ca0f8c57480c305e62c4a0eac2fd159201920e1c2fd00ca2b240514147897e27ea06dc3e719de0bf403287370e622d4433d91b50d4a32fa02bc0570116019447880db105e25bc28789e50b8e1554206812982ce1d744e5814d2265036e4b780cf837e2762032c065081a033a069c9d313bd033e03280570a1e26b4045816701b625bc1fd89fd0b1a04a406784db01a504a628785c7105e15544f280d51bd5036e06d850f0eba059c2e3877b0f6215544f28e031eae147479c88d10386272a06dc50f0eba059c2e380db105e15544f284ef1bd6001c28e8e4d11a21edc2d7809700ce1b4c15840db92de255c2c7854707f62e6406ac14d1395034e069814d17c9034e4e489470a8e16340cf40cf8a1e27940678a35173223a4006814d1ef607b44e440cf95da16cc28789e50ba616344f4409587c6)) (q (ReplayFast.packedGroup 6 0x8bc79a81fc8403080452e896f00ae02e410d89e3133226b44ec89fd0e960c4a10dc3ed1f96470c84e80af05ce0a9407b42018402086625d89e2841b12ec172420983aa07f2100d0a114ba200c0ffc1d5045e07f62da81fb80b627cc54789fc83db0fcc0a741e7957a20f457241e587a2163c0e0814e8153156405440ef8b6e151c0778ba883c706ec31641dd87a20b7a0ecc5931ec507467598512815316f44904013802602a2090c58b024101be071806e838f0fdc159419d87be06720e1c9f5000906e62ae8004836b05f430d402d82f600b20d7c8770009015e17e8056834b0edc17d41a386ae1d520cfc17d0da102a600b80a883370f442c4811f0315065e0cb827b04f236420cbcecf0bfe3c1a0c5c5b7037a070c2e941838d1a130410641599606056456940a58b6e162c0528bc482c3047c047406b8e56162c3c19193035e01aa0acc72b06ee0bb205fc58907ea06fc05f414f8b66151c45d414b8cda2bb2080c173029a040205fc5b7017d05162c581968267195c1c0877f0f021d34084871f0cfe1bba094c0d702960692092c5b5060104862da8302821b19348a7410187ee0bac2d983770a8e1d4418783490ac2234a077cd8310dd036e0e0835481a7098416783c706ea060c53c830b11121c644228c490f190316760881111d215242ad824081771cac05d40bf86fe1ffa051c547014502ee1bb855e81470ddc208408f8a862cda02fc05f12de0bf402b808f00b614dc5cb80e50ad2028c1f283a1055a066a051c03114ba0042047c011006203ec52e403185fa015c0478ac90d460bf402b808f081a2b240518f35172e0d3c1ed909118c203945df80f700620ffc0bd8143021a05441b989cb12ae27cc4fe85470ea245ec100871913d606d419940a385fa015c2068c61011e2b245cb83db212209f43ae89cb13f626644c289f30ea20b6c56040978136077204ac0270676258a047c05f12dd02064fc8997130601944f0405f811e0044040805f105e03ec0df8ae715522b5c85d8314811f023c02fc081012a20bc0d082fd0b8e015c02f8fd700b627942aa812913e5017e1ff838700be0fa204ac8ef0021020604080cf0021023e209801081030f9c00881a105fa171c02b8d5b18c20ffc47785af1b0220bc848840d232e105404b8cc702ce1d7430889e50aaa038c2e68081213e38040d18dce810327bc32b897c80cb1a3426086fb0ba1018e177891c80bf350c3dd405380c634e2008c01105fa01942e38053018a0e8c3dd83a318a22e82029c01107c60bf4032826500a6017c040808f1aa2016c43b8a6d012a20bc0ec867d13b227f41e68797126e232c4f285d2812b004417e8065011e014c13283e31aa2016c536808100be25bc05f89d913fa272c04a80a3024a253a051c3e3012a253c4be837903f9023e029808f00b629b400380a2811f020402f85c70f82004417e806504ca030c7d083931c8213fc047408180220bf4032826518220202059c14d0afa02ae26089fa8147016c02f801105fa0194132805312ce27744e889c513de0dec52288f3112241540f3894f0eb625f202fc01105fa01941f1826500be3544040405f80220bf4032841b1a860ffc1f182650f120d32013c05b0a8e259a008c05f0022151c0f1401180be016c0298a6d0022136c17e8027014621dc2e988e91ef6048406d80ee8147009c00881330145009e02f8053002220bc013401180be016c0298a6d0aba0bf403289e5002227642e988e711e63ddc448896f13e626641fa8c1917322dcc1e480cd0286272c8e7807309fd004602f805b13ca0bf40328053002202cc05187b10521028e02f805b00a629b40ea85d311d2204450689e280bf017c00885c70156034c41780a3017606e2051c0ab00be150400884cf088216940b0405f8146171c00880ab01a6017c17e84db01df20bc21689fd13b2255c1fa819e80bf028c2e380110156034c02f80db81b616344fe40db870e0bbc1ed85b70ba623a47bd89fd133246e44928719180e255a02fc5c701a6017c7eb842c80bf171c06984db05fa3f5c2db85d311d2204402f8b9923c2013c06d814513fa202c4ab40db9392067c4a340d3a3ca0dc2059ca6d016502ae055805312de16dc059c9fd1332181c4f540ab81b60042051c05312dd017e1fc89ca8023014c008805b014621dc08085b323c623a44798f7b1122048402f80b3044e034c53a89970e12263a02fc011014621dc029810123c623a47bd88110d6e171c05580ef052e02cc02f412192c625b483a895a8203016c4b389dd13de264c4f885b71799028e008805b0166028a05fc3f507f226fa059c40d0022020602d802f800e27ca013c1d500b629b42e988e711d23ddc4088027005e278c5b98672805f016c4ee80bf129d009e4b1893d0d42256a008c0811cba03ec17e80650136014c71a832f03ba00442a0802f21c6040485d802707920fd404485cb0b9203dc07c80cd013a12fc5f78952805f134c4194027820242ec16c90da8023020471a8e5d090239a4008808908d2117c2328e711ca23924376862f150a38645a980ed096236b2008c2fd00ca026c0ee80150102397407d8053053e35bc07b8011004e100c0fc83ab0ade0e24713903902b242dc7208e511bae18f400f891e804f39a402985c7004e15540b38e2c804f35bc7348e3500a60bf4032850f0a9e) (q (ReplayFast.packedGroup 6 0x2e413b82d30489008617e85c70d7627942aa87271ea9004e006919714b9003602d89f3002600444de8013001a006e15e89fc8027016c4f985c7001a006c3db8025002623bc1488057137a004c2e3800d0f6e009414889e307be00ac7c681d1035e16dc2a3808101562a3a00dc05b13e6009400d8021016a017c4de8013001a009400d8021016a017c1ef909100b600e41c8802716621f3a01cc0250036008405a805f07be3e341718013001a278c2db817300b6171c2a380390d7615544f584c70e5601ac7698997039a260a01cc547004a006c01080b500be0f7c7c682e3002620941ff81790342016c2e387cf0b52414c07182052006171444282c30dfa40ec1df831d03e62612010c02113c500ae009800d00ae016c01390a1135a00ac016c0a3139500ae4e48101132d009e84f875d0b8e1aec4f2855502b21c9c7a9402180ae26f40068226803723bc009400d80b627cc013800d0026006c4f1858b0166272a00dc00d004a004c2db89e313f6162c2a3802113c6009c00985b7001a27ec52288eb0faa23b448a88e91022239c45a85470982162c00889bd0056373463181b512ae25448ee862902d204a400d8117014226143e88132804f016c4f98025001a004c4778dcd00be009c28f89e3137a27ec4e5858b098203ba013c013001a23bc6e685b713c627ec4cc89850b16009a015c9e3005a004c0a289ac804326640158065004100b64f18013001a23bc6e689ad13f601144cc400d804a356c006402b93c6151c4ab80a513310036006801300b600ac0068011007200b44de4039804a1ec4009805b0342059c84f875d01aa3822016c00d002200943d883e107fa108c7f7802d002219a40ea91e311d2204409a89ad17922662016c7b107c2200c35388590f4e36dc36b8a94801b016c4f980130342016c01286cf07fa059c6ad8057037a1ec484f875d01623824101800c805726940a282e4804b00944ec801300b627cc00889bd078e278c2c583f5029d0096067801392de0094009801102f610042da802b045603945cb807d038606e409f85d500a623a44a280af136626e47bd8229137500ae0168025005608bc02d85b5002600e403789e280730714017402d805608bc090802480570094009805b005604fc05c802e8057048c012c96f004a00ac009805b0d6200ba015c9d913c6016c4f9858b045e004c1e381ed135900964b78013002200ac01689bd13b2016c0128039129e27bc0d682e48073009401c89e303aa478c4748811134500e64a5894112a60b742608878804b016c4f98ae90d7a0f1c01c802480df27ec2f189fc80730394008805b0b8e318c119402d8056087c4d6402b8026004406989bd005608644ab85b503aa1754474881113321a844f1402b8022016c57486bd0056216c012c1d512ae086402d85b50baa239c47489e313e627f445a88111ef611dc375818f031a1e5c47a84b7011a009408b86830d1e1c84145402b880e039413282c322aa05ec3e28c63005a044438e8039034a00ac037849f05f217b2069c013045e016c4d689f303aa27644ab83cb03d9009e2a380648027004c069802712de04fe02d813f030614dc5cb86b10ad217a41a7900300be42ba0c1c13f0802015c3d083df0f1243746e68ff310fe067c33a87c6827f08ac79a822f0372278c2da81fa804f25bc069805b0b8e05ec200813f00a6022c0728b97015e009a029c05b0b8e014c090413f81a608ac091c4010d9e08640ff40d392de004c02d80d30a6e03945cb856914ba198426f834f00be42bc86e822081a7004c52e8057045e034c02d85c713ca15543dd86bb1eaa1c9c4fe40d380ae171c6e6812300ae016c2e389e50aaa06cc1c781d30eba3c7c795909f0419004e0fe80d3002625bc03ec23500b6171c03e80278f6e0cbc013407d80fa2e5c072817b07fe02be02d8111012b017c4de407d80b6171c029c2fd00a6009e5cb80e507fe1edc09f8de3104a2a0c013405385fa14dc2b48b9701ca05ec1ff805b0b8e0f84088813f13f6009c7c6911504fa26147e38998804f0d3c5df826d0721004e06981fd00b6171c009896712d624c44b085b32142256c16e8027012a25b2013d0a112b6016c4b385b312c6162c7e590dd015e269c7fe80270306019435e869f12b1004e0098a5d21421adc2e387bd13fa26644fd868b1e2e0b744ec40138a6e15d42b48b9701ca101c0bd805b0b8e044452e801321ba3ff402987bf00f9034e4b7822f03fa034c0f7823584021f3a104d09f13e507be0698121838608240e1840100b6171c1f0813f06e626b44fd89f30d8616d44f185470242232c473891910de22d427b8bb3130a03347c68ff11396427c0a182eb03dd034e52e90a101a6070c4f189fb135a1bfc4fe40d3a142276405c805b1f96437404e8115046a26944c980d3138908d605c805700b6171c119c7bf071e074c84f8d4c843f0fbc4ec41fd83fa087c4b7822b9ab6016c10886a300be08ac4dd8945136614bc4c4422b9ab6278c113c5b5035e07ee25d81fa843f25bc0fe805b01ca2e5c52e90a10172087c110c9fd13c6266483a8935115e1a4425c80f4843f0ab486e421b928a07044d8411184ca318c08841fd843207f2100c0e10cba3fc20fec201045e015c02d81fd0436258c4b38a6d0b16080c547896c84373cd42da81af03f507f6100896f03aa) (ReplayFast.packedGroup 6 0x3e415284651f3e0eb448640b98b3e001205bc745135902d62df87b5125502ce5d785750e8102c62f88d24815f40240f540ab82fa038c8fb8b1d000902a67eb8004814b1b7c44086e50dda3d62051c3cd1ec1028606186a90949027e47b809591ae022a00ac78907ce2e1c20285c102f6168417785fb0bee19d433c87592302351c2c2810f09b20dac3af80150712083a003c0071059023e0038ac6811b001c51d408b800e152a040c007098501ae0038afc80cf001c4fb4005800e0012032c2651b823eba02fc5510b7e3f9a02bc2c9034d014e0339084808b001c51e40438b3e2a2a017c02f14462c44796876f1ebd00be38c88e116223d3c3ba8f2e805b001c5844027800e2a72012c00714dd00860038ab68037001c5654013819a0ce2008c17307a61e0c17588232125003626385451665001e009800d000e00440df81c112ae25bc4f9802701f609cc16091b313fa26f408a89eb13961d2c0ec4013800e00440df802f12dd00460098025000e0aa40084013800e00440c0804500ae003400983d90f1e23c44ec8081005e1004393893313e621948d985c30c9e014c4e58c8901ba055c0ae82eb06ee44bc58e82a50876022c0e5804280270034009802113b1004e008801b00260096564802f13e5006e008801313b2006c0088007005e060402283d1135a27ec4f9814713321b0c2da91b30c9e098416889cb019a017a00dc02f00ae00342e380c307ba3e0c4d7829904ce27cc1ee8909018e231a009c2a9000d00460468956800f00444de8007001a029400d400793fa001c009800d23ca006c38983d1005a009201cc5ab087234a4044847100ca19ea016c58f029227ea012c0070a8e27ca009c007001a004c2a3801b0b1e27644e589f301b6222440891dd1d82045469e89ea802700b400d85470b1e27644f9815f12de003438987d32382223c05b89fa800f004c016896f000e2b244f94013802616dc006801b0b1e0f440cd818b0ba6045447389cb13d63ddc5b980a28027006c0128039001a27f4050858f005a004c450802f13f623a44b788111ef6078c314926711b6276404e867d1fa2266201cc03900350096012801b007200b400683d10b1e27cc0af896f1002062a012c01b001a00b401283d10b1e004c45089fb133200bc47488ed11d623cc4b78811122a1f54448818b0c5229d404f89d907c2051c094811b00d63e344c24039805a00e44f589f30336057c4b7401b8036255a01cc03913d5022e69e8ff51a51019633885d88037009c00889bd00ca00b44fe801b13b227cc5f88ac912dd00b64d6802d001a02544ab808f011602967c589eb0f1e006c050c7fb13e500b604a808f011600344fe8957014202944ec83f3005a26641678bfd000e0454051cd3d13e500b64ec808f0116171c23c87bf005a028a052c00d13fa47944fd80a513320b4436986c31c61029600689fd07c2023c04582fd0d5e001c80f89f30c9e24240eb8194814302544ab808f011603144f54095811e022c04a800d000e09dc18689f2812b023c0458095001a27ac0a58d4b13e624e40ce889113b21fac40b8998812b009c4fe408f92de26b40478057012a004c050800d137a27cc7c587fb13d50286047805712ae26f40328bf113b102560f4808f811e028404a89fd0026028c006409593fa00348f2809505420d944cc40a18b1e20f44fd408f92ae00340478013014227f4051d1c113e502860328057012a26f44f583c7017d02561fd83d6811f019420c8ae50d86079c25f80a8811b01944ec408193fa464c4de407d85ae03ca037c0cd171501ae16d86090cae042437a40659fae003202fc2eb07ee1c342b185650569016e86883850331014e2008520807b047c4bd4039898e151c12040318d5e37d2017c007011626f400681db00bd001e003801313f616342d984bf151d009606186af07d63eba003c00d004a004c0068031007227f44ab89fb028e0f842c78f6d11da24540178006807300c4009800d0b8e1efc00d8479133227644ab89fb0a8e0dfc45082dd22dd00c652682fd0026143c00689570b1e27644fe89fb028e151c1f0812511da23ac48a87d5005e427c4e5875d06ee3c8c3bf839110823c0c07286e30da63d2a017cf8d005e26144d686c309ed00be0728262804f465c0064013801a004c00880271fae47942168031128a26ec07f80110b6600bc006403180260af40068021004f004c0088027137900be26591e3025e26d2013c9d90026006c01380130022143c00685c70d4a0a844cc802f0182317c3c6803d0ea640cc28089e5032d00be013896f07ea00b60f28956804f009c009800d0a1e00b40728263005d00b64d6895713b20fcc0f24013801a004c0168fd700720114153803101860c6a022c057045e06f44a24039802600b40458211012900b600685c7005a0e6c4af81bf136100b6006808b01ca0c1c07a821b0186017a015c0c124aa0c1a013c00d093a0ea41d28273022a03042878025011e009c7b481b101e20544019815a804f09dc4f54025a32e27f2009c025001a004c7eb88f1001a47947eb842d08020804016800d04c603741e99193126e1f644ab816113d6009c04e80bd163a06440ad82f509a60892013c0f9209a021c2ba8176804b004c0068021a3ca27f2009ca5d0026171c3dd800d04e6030428789fd004204c409580cf12de)))) (q (q (ReplayFast.packedGroup 6 0x30d41c880db0635005e00b8c351d6609941ee83ff0f2200342ce85530e82033c2bb8579078600642828305030d006621e843f11c600a428340178aa6005c1d4826b003203dc07c80e3127615348d7843f0872032a00cc54d001a1d141ff801707521084135808902ce0e4471682a4802f0014006854d0e8a005c0b38e2d012d005e04b854d001a1d140b3801b002e1ed41ff879102fa3bc426983bb01663c244db889b0bb60eca00bc59d00361ed41ff8791002e026c0128033196e0064096810b01663c2421c85530a0500962a9801701ee038c07c8b1d021604b41ff859d00361ed43c880b3216a3c242814017802e0ffc3c8801b0f6a167400680f5004a153407c80e90eba00cc4a8812d0216154c1c880270a02119c01740278a063b8c2354025890e005e1ff800d006e00943e780cb002e037c6898c61026d00961ff80e323360b0c417917f055d006e1ff8427074e1d14006801b017e3b6401280050b3e24ac83f80b90ae6059c2518113163900961ff8427001a02fc76c801b074e378c7f7874501121fa407b80f902ce037c01d80190196044c2b9892a8037179c1ff8fef09d6154c09d400f98663a5a006c06700363994006800f000900361ff80670036399461a802501f61e44006840d006a009c01e802d0e4e27e201ec3172275009e01a8e650a9a1aec013802d953e0e0475381cd1329009e393872b15fd006e033800d07fe0d6c00d83dd046e39b43068e851f7a02ac0d1401b80ce0e2c1b980a901f600343a3802d0e4e00142cf80270f6a006c2f3854122f62842013c00d06a60d6c1c58067004a02a407d83ff007a02ac02282c50752109c520802700d100b6012802c80371034033838b006a00341ad801a805b10341c5806707fe1e445508035001a0d6c4fc801b8f6a006a012c06707fe1e444fe800501f61c9c36c806707fe1e44006840d001e009461a805f1d0a0172012c6d9001e019c2cf80fb0e4e02a41ff8791001a10341ad8353007a02ac0228aab058a0ea42138025005a15340348956804b1b64012405d805a0096320831701620092016c6d9005901161ff86471d0a3ef47df907f24fa107c5ee403d85860474163402da2761d642fa86270cce009605288811e1a1b8478c400f80ce167c00683ff1f1a0ea489a800f1d09006e00d85e708d201fa006c06707fe1e444fe840d004a0e2c00689bd004f26142a980050bce02dc3da89fb06122664061904c80431684033401b80ba0bfc0708cb3042e0592006c021081a1e3c0128045030204ec1c58403000a006c6f1859f1256109c2f38035017241fc2b983a9005a025c17b82c51d5a3ef47e284a108ca039c4b9803d12f600344be401b8f1e1aec0c0813b011e006c42f806a804310343c780250d7601140c0813b07160dcc201841f011a023c47a893310ca009c00d806b03ba047c60a81cd17c22f8c174905700410236012804500d31ed420f840d0f1e1aec0c0813b0b360dcc2018069159a1c9c4498933126e21943ec89e703ba305408f877d05d2377c5f18be1078609d4132899480d30e2c1b989eb0e4a20d449987d5000a167c4c286570f0215042a2821d0bc101160548956806b0784868803501f100b603485530d761c5a012c40d08060abc07981270852424461a83e1004a286401680450f6a290450f8309142100b60468a1d0f6a03fc51f4025a1220f8421480d3004a00b43da8b0a804b034c07d80f321220ea43f880cd08060e9c1b581430e460f142148c35024e040401287271f5224b44998f7710ca043c1ce8108821f16f40d54109804e04f401041018f6a2a7c55c8a71039a0e042de87271f5224b44998f7710ca42a40d540d3881a03cc0938c3521220f141f08403074e0dac1d487230fe203ec0a180cd01fe04042de89990d16236c49689351eee21240d5839f01a62612080ca4f0612295207fcabb1542073416d825a81f710344de40f38852100c2069091074e0f841b481f9040e0afc00280670f6a167c07b8fbf1f7a3ab4057873f08ca00ba077c48b1d563e4c04040e584ae09741ad84ac81c305b4773409f89c6027a06dc0c3000903561688f1c81a70b6c13f40cf8ad625fa063c3f5079a06ec61840b98ada40fa05bc56d1f59029e0dd892d126e3ddc3ec8b8b22920334540408381f60012000c0b9080200047b98b19019a2eb405480b7018e020c5628acf0426287a041c0b91396031c1e780b704c20b443a286d90da62c640668bad01520fdc175808314860ee40b88c97014d020e1e780b704c20b4420080011ee62eb43c187270f26020c49686bb19361f92063c99900020224062cf51000902e60008b1901ba488436c91b302aa073c7c683dd017102fe27582aa80a3195c16a8f0a80032c6406e92210db20004043805102aa073c05cc0051632037415280e1175a167c5cf840f163a10ec05884a3229e11ec30a846e810f02e40074051963203843a2820b000202dc3ae86d90da61b0c4f9909f1de6120c1688f1a80031d1436c86d3163203740709221080202dc2e0817b07ba108405c800f0bc20d4400080c301f20a94043845f08ca11a40aa84a503261b0c3ae89f3213e3cf46cc8f1b1eba3d2c76d844902fd00060bd840107ba488458c80e10842003c1a88c3d0b8217847c1808301ba11fc05f8f9d16ea05547cf8391000224340288332817f) (ReplayFast.packedGroup 6 0x14a020cea100823a4400f8e97008e18648b980030dfa024a023c00f000e11b2020c01f1d2e00240078d71000e3a5422c8e8f00823a748a184e10129010600f8e9708b245d403380411702006c7f24041a2ea16747f291bf00360c94626401f801e001c74a86550eee1dac7468e9f008e01040038e950ee23a743b58e9f0eee3a3402384e71be2193438786550012003c6b884752232376400f80fd00f21f748b1850902a5011e0038655001e11ca020c215008d00ee81c8e9e801f003c2338e97000e3a54020803b1be2003c22d8e9108ce3a5c00180071d2a024c3b88e9d0ed63a7c1ae90b08077003c22d8e9108ce3a5c31780090006001c74a81f10ee23a844538e9d11b2188c045876b09b63a7c03388690d0a015c00d8e990dce27ea007c0090006001c74a8e8f001e118474b8ea10eee18143b8876b1d1a3a7474f81391d0218c404f8dd9064a07dc74c84890dce00ec10a865912022304040403b800e3a5400784611d2e1dc474e8ea10ed63a7c3bb8e8d00123a3c04f8dd9064a07dc0308b291b7e44dc01d841d072242fc35d800d0be61f3c7588005203e067a007c0031d22024c003846b1d2a003c12886631d1a1dbc3ba80051d3e3a74750870f00da23ec33b9107175e1cf2007ce91000e11ac0358e8f0012000c74a90e71d32003c74e87750ece10c47468e9f112a04e4706908b1d01003e003800f08d501ae0038e950c7218d431e8e9f1d363a0412481391d1a1dd474e800f847a3a82004c50f000e3a540048e97001e1dac3b88e9f1d3a015e8258003036e0434029c0931d2100260038e950a8a143c004805308c2119c74885150a2e3a7c6f8864100d600142d280571d1a1dd474e904b015100260038e950a1e00240038e95000a12042a280751be2145c748846108b201c203ac0071d2a00142cf850f00ea3a743ba8e8d06ba426c0b340758a1e3f92029c00f000e3a542a2850f00d6001421c85a500a6190403a8df100ae3a343ba8fe51d3901d60038e95000a12042a2806b087201c67478d71004610cc44f87e70a4d015e816835d09a2140a029c0071d2a143c004ce9f208e14546f880091d21003e6b880071d2a15142878e970ed61dc43bb8e9f1d3a3a348818e8104ae32bc025800512f6003c21c8e8e808f4444657401d809a111c0388007000611cc2f39037003901063bb8e8c803b113431a863d09623a6c7408db10dfa20fa007c0230c0a01d2003c0071d2e011c32b80971ae2019c2a980071d2e000c02386e71d32014c2378a5b1b1a00747508e91001e1b642588db1243e3a7c02089291d01014e00180971ae2019c0038e97008e003c2a8845700a63a3c6d880ab014a0cf2023c0971ae2019c2a88003000e3a5c02b8db1008e12c474884571d1e181401191551ae2001c74b8e81195e18c4869405780ae01dc7484057800e025c02b8caf042a13d40544077812e001c02b8caf00ce15448aa4057812e35c40038e9700ee36340488e9108ae015c7478023000a120482c409180ee36340588e81012e35c404880670aa6000c0038e97088e18bc026846f14b63a643008659095e23f40598e9a80ef02c474080971ae2024400180071d2e00740778e8f08ae3a44317804d095e01dc74d87dd016713d415f81851c1a03941ac844d20da3a7a058c0971ae2000c0038e970c62012c0588d8d003a13c403b8e8f0fc20dbc22b88c1120a3a440408659095e123430189291d363a6474e90f11d3d02c604b8d710096001c74b863101623a4422b92231d1d02c604b80071ae23a5c31880670aa6111c2378a5b1d321804872409780ce154400180071d2e119422f81b71d1e3a4431780b3012e13c405840978166019c2a881b708be3a442328e8f0006001c74b86d9001e1b9c7508e990112000c07684f51b1a3a04755816311f6025a059c0071d2e019c2a881b708ca3a3c00180ed1b1a195c0774091800e3a5c048845f1d22019c2a88e8d00061db43b98e9f1d3a412c04940919d1a001c12e80f7000e3a5c6b8823b00ce15442a98003012211bc07c876d0ee6296c74f8e9d1d321b9c8258701130102460038e970476019c2a8800308ae014c7478c331d360294011862b20b1015e048862b0c623a6c740805309d20afc02b40b181da3632055c6571d2d02a60498002812f0a0c74e4007800e11a46b84007800e000a03ac0a523d1001e22e8e9100ea197c10a800708c63a3c011804d00ee12bc3ef8e9b1fc2025c21a80a58902001204bc60b20123a6203ac45d1d22001c2318e8f0046013403a80050fbe12047f084af086a062474d400788ba3a442318e8f0db2001c74c86f9012712bc74d408f903a3ddc439888707e102361378093094d006e2a8801a80ff09643cb406d8e1e077a034c59d237d00de7ff8036801f3abc0074015802a019a008c3f90021001e0118006806b00d403340018002019a032c16f00cd0086010918080171654005405d853a0304002405780da02441a080ea8063001406280671682119401840458a9a019a01ec25322e60db201dc23100cd00be0178b4a806f45548a782c2806b0f9c019c7af0f5500be1fa82cb110e22247bb85bd07ea015c5c5402d8d521c1a014cb6d1e662e32013c3951c1d00963a2806680371ebc2ef401980361ed41ff879107ba099461a801901b60a4c125823f1ea201941624019801a)) (q (ReplayFast.packedGroup 6 0x170400089d91efe10141bd89ca801b00044ec800713320f24001896f00ce00145cf8025135a0b3c82d8887109e004400589cb11161f54444884500121ee4006800f011209344f589f30176157c4de871900422a8c0784011801227ec003899900022764001896f004a26b41f98012801b0004001896f00ce00145cf80090f7227640038999079200944d682cf20b6221c427800b11161f54446891513f6167c84d85410f021dfc38c82090a9a27ac39589bd004219f429586f0801700244fd8007133200044ec800312de00944d683f300ce170420280131efd00260048067000625bc0028b9f0f5e27f401289ad000227640038999059e0f241f9809d018202f429889571396166c1bd807f20b61b7438a867d11121c644f5881101590026033800312de00145cf87af13fa00944d6800113b2001c4cc82cf07e603d407c80dd001226f404189570b36002c05187150cfa302c4f5400b80ce000c4b7800113b20e0c1bd8985139602140e7400980ce000c4b78005173e1ebc4fe8025135a00044ec800713320b3c1f9837f00b21b6c2cd89eb0022255a003c00312de019c002859f21362e7c0008031018603e488789fb08ca0282001c00113b2019c00281a107ea000c4cc80311d66030c4fe89570376001c4fd86a91e5226f40478ea90a51001e0008003133200c488780050006266423c89fd000227641fa80670b3e3acc0618957037600244fd86a9246200b4253863f08f61b5c7548006801300044ec806700062664759895703760014061847913fa0fd4017807d130a26b41328fa1000f3ca44de40038012000c4ab85bd0002276400389fd0b3606ec004898505b20f241fa842b018e43d40538f771112069c0d48811009e03f429c87691015000e00089d9130a0b64138800500ce167c041805b000626f2004c009135a00044ec800b06ca255a005c00b00090026004800113b2068402289f3001a272c0b382090eba0534082837b1bf6255c417838e801b0024002800d12ae026c008400d800227640dd800c802309cc0158ffc801b001c4fe800113b20fd42158f291eee26f41c480288013001c4fe89eb0b2600044ec83f5001226b4167805917aa26f40dd808312ad002600285bd13d627f400089d90a7224b449c8f77112200240dd8957001703042434009800227641fa822d034e050c0064007800227640338005000e26b400485bd232e255c00589fb0d4a00d43d78033137a0ea414489eb1d8219ac12f880f139626147bb806f0689002e00089d905ba0014033919712ae16f40048007135a09c41fa8d01110e22247bb88111716069c0668143001a002c4de8ec113d600444c2907b004d004636c859f0072154c21c808908da0df48aa80af058d003e32a85530872022423a400b800e26b400089d907ea16f400482dd1a02221c7bb81a7028600345c580d101ae033444587d5111a24544448811000a465c4ab800b13960e644f9800f130a001400089d9232e255c00881c913d500462ca9149013a090a007c3e7102200044ec82dd07920014033859f0282195c33e86870d021eb46a3871913d61de42ca874f068604640c6400b87ce050c00680cd0002276416e800500ce465c4ab859f066a01cc4c281410cae19f43d68d470e3227ac01f800a801b00044ec837306fe0e0c1bd89bd130a018c4e540098002276400281bb0781001e00089d9000a465c4ab81bb000e00d44de837f02e9001e00089d9000a465c4ab81bb10aa27ea000c067000a001c4cc8009135a00044fe91e50f6627ec369852b01a9000600489ad000e26640338005001a27ec3da800113961d244de8255130a41ec16680028003019c00689fb0f6a00244d6800112de0364003899904c2001405a89f32126004441089bd10a61d8c0e38984801b00244d6800112de03641fd80071332019c02e892f12ad0026033805d12ae001400689cb000225bc00b806513d627f441a892d119e335c02f89f2800f001c004800500ce167c00080c30ec20a52004c00112de0014033828d13fa19f435489fb000e14ac369800913e6030c07a81a1052a026402180f9135a03641ee805d12ae499c233892d00a23ddc4c290931f1a272a004c08700cd001e00c80668003019c00284dd000227ea001c1cd0006003c6b880071d2a0124025804d1be23a0474880091d1a19bc74b876b007500260078d7100963a040268e910ca201246f880071d2a1dd43b78e9d20623a7a001c06700063a44002800f1ae2007c74b84591d1e008c32180071d2a002474f876f1d1a120400d8215048e01e474087df0fba18ec7f086d5086601540fa84e31be20cd46ec810700be33e200dc59f000e3a845ec80b70941000e0038e9500123a7c3b38e9d1d42007c74b800f1ae214f445587e70006006c10a823d0125006e007807b1ae100260078d7100363a4401b8009003a019a00dc037003e3a5c3208009001e35c40038e95165230a422c8e8f00460a1c03c8e9d0fc6185c38788d90bfa022c26d84e31702019c3a18dd90b420f9c1928fe5020614cc00d852d007a19e43cf4037803e3a5c320800f1ae2001c74a8b29185208540208e8d0eea088c74e8ea11d02185c38791750bfa011c22c816b1d7a019c1b1836113da1ebc69880c9006e31341948068808f007c74b80071d2a08540208e8d1d421dd474e8003047a) (q (ReplayFast.packedGroup 2 0x44ec8067004a26b4003899907920b3c002905b001a221c4c2884f001600444e583931f2245dc2884005801227ec001896f004a26b4003899904c200044ec82cf0792019c0028b9f0b3e0dcc007801110a2214c422888d0f7218941bf8789139626f48d9801507ce0bbc147808d170d003e033800312de) (ReplayFast.packedGroup 0 0x312de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35802 : (runProg 6 (evenMask 217) (s35802,get4 s35802 0) p35802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h60 h63 h64 h76 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4117 u12 12) u63 63) u76 76) u127 127)
  have u81 := (R (R (R (R Z4118 u12 12) u63 63) u76 76) u127 127)
  have u33 := (R (R (R (R Z4119 u12 12) u63 63) u76 76) u127 127)
  have u97 := (R (R (R (R Z4120 u12 12) u63 63) u76 76) u127 127)
  have u72 := (R (R (R (R (R Z4750 u8 8) u12 12) u63 63) u76 76) u127 127)
  have u39 := (R (R (R (R (R Z5035 u12 12) u63 63) u76 76) u103 103) u127 127)
  have good : Claims4 f s35802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z5064,Z971,Z971⟩,⟨(R u93 Z1582 93),(R Z6298 u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z7381,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3595,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1118,Z5364,Z1118,Z1118⟩,⟨Z1924,(R Z6458 u88 88),Z1924,Z1924⟩,⟨Z2738,(R Z7489 u88 88),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z415 1),Z3795,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1322,(R (R Z5849 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2182,Z6590,Z2182,Z2182⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7663 u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z671,(R (R Z4948 u12 12) u76 76),Z671,Z671⟩,⟨(R u60 Z1428 60),Z6092,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),(R Z6873 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R (R Z5137 u63 63) u127 127),Z996,Z996⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6344 u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z7417 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3642,Z256,Z256⟩,⟨Z1149,(R (R Z5417 u63 63) u127 127),Z1149,Z1149⟩,⟨(R Z1971 u104 104),(R Z6488 u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,(R (R Z7511 u64 64) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z480 u12 12),Z3858,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1347,(R Z5970 u80 80),Z1347,Z1347⟩,⟨Z2217,(R (R Z6628 u64 64) u104 104),Z2217,Z2217⟩,⟨Z2953,(R Z7709 u104 104),Z2953,Z2953⟩⟩,⟨⟨Z724,(R (R Z4970 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1477 29),(R Z6138 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z7069 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R (R Z5189 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1755,Z6382,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3691,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1194,Z5568,Z1194,Z1194⟩,⟨Z2044,Z6520,Z2044,Z2044⟩,⟨(R u39 Z2793 39),(R Z7540 u104 104),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4906 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1374,Z6006,Z1374,Z1374⟩,⟨Z2242,(R Z6672 u64 64),Z2242,Z2242⟩,⟨(R Z2995 u124 124),(R Z7803 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z793,(R (R Z4993 u12 12) u76 76),Z793,Z793⟩,⟨(R u93 Z1498 93),(R Z6188 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z7091,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z5264,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1854 100),Z6426,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2666 100),(R Z7469 u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u72 Z331 72),Z3739,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1222 u8 8),(R (R Z5742 u63 63) u127 127),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,Z6556,Z2150,Z2150⟩,⟨Z2846,(R Z7571 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z558,(R (R Z4926 u12 12) u76 76),Z558,Z558⟩,⟨Z1401,(R Z6054 u88 88),Z1401,Z1401⟩,⟨(R u45 Z2307 45),(R Z6708 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7844,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5027 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1530 93),Z6222,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7269 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z981,(R (R Z5072 u63 63) u127 127),Z981,Z981⟩,⟨(R Z1604 u127 127),(R Z6316 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2527 49),(R Z7397 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3615,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1128,Z5384,Z1128,Z1128⟩,⟨Z1936,(R Z6466 u88 88),Z1936,Z1936⟩,⟨Z2748,Z7497,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z440 65),Z3813,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1329,(R (R Z5868 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2186,(R Z6598 u64 64),Z2186,Z2186⟩,⟨Z2893,(R Z7671 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z686,(R (R Z4953 u12 12) u76 76),Z686,Z686⟩,⟨Z1441,Z6114,Z1441,Z1441⟩,⟨(R u45 Z2330 45),(R Z6941 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3471,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z5146,Z1000,Z1000⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6354 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R (R Z7426 u80 80) u88 88) u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z3649,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1155,(R (R Z5463 u63 63) u127 127),Z1155,Z1155⟩,⟨(R Z1976 u104 104),Z6496,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,Z7522,Z2776,Z2776⟩⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,⟨Z1352,(R Z5982 u88 88),Z1352,Z1352⟩,⟨Z2224,Z6638,Z2224,Z2224⟩,⟨(R u60 Z2961 60),Z7715,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z748,(R (R Z4975 u12 12) u76 76),Z748,Z748⟩,⟨(R u93 Z1486 93),Z6148,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R Z7078 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1025,Z5197,Z1025,Z1025⟩,⟨(R u39 Z1782 39),(R Z6398 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2613 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨(R Z1198 u88 88),Z5645,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),(R Z6532 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2817,(R Z7544 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z528,(R (R Z4910 u12 12) u76 76),Z528,Z528⟩,⟨Z1383,Z6014,Z1383,Z1383⟩,⟨(R u60 Z2254 60),Z6680,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3002 60),(R Z7810 u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),(R (R Z5000 u12 12) u76 76),(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R u29 Z1502 29),Z6196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2440,(R Z7106 u64 64),Z2440,Z2440⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3570,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1864 100),Z6434,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2681,(R (R Z7473 u64 64) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z343,Z3759,Z343,Z343⟩,⟨Z1254,Z5797,Z1254,Z1254⟩,⟨Z2155,Z6564,Z2155,Z2155⟩,⟨Z2853,(R Z7610 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4932 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1408,Z6062,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z6786 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z934 u81 81),(R (R Z5040 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1534 93),Z6244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7299 u80 80) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u81 81),(R (R Z5087 u63 63) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1627,(R Z6326 u80 80),Z1627,Z1627⟩,⟨(R u49 Z2531 49),(R Z7402 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R (R Z5389 u63 63) u127 127),Z1140,Z1140⟩,⟨Z1945,(R Z6474 u88 88),Z1945,Z1945⟩,⟨Z2754,(R Z7503 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1335,Z5939,Z1335,Z1335⟩,⟨Z2191,(R Z6608 u104 104),Z2191,Z2191⟩,⟨(R u113 Z2927 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,(R (R Z4959 u12 12) u76 76),Z696,Z696⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6122 u88 88),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2334 45),Z6952,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z5172,Z1004,Z1004⟩,⟨(R (R Z1733 u33 33) u36 36),Z6366,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u49 Z2579 49),(R (R Z7430 u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3677,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1167,Z5495,Z1167,Z1167⟩,⟨(R u39 Z1984 39),(R Z6504 u104 104),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2781,Z7532,Z2781,Z2781⟩⟩,⟨⟨Z503,Z3875,Z503,Z503⟩,⟨Z1356,Z5990,Z1356,Z1356⟩,⟨Z2233,Z6654,Z2233,Z2233⟩,⟨Z2979,Z7725,Z2979,Z2979⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4980 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z6156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2381,(R Z7083 u88 88),Z2381,Z2381⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3538,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1035,Z5211,Z1035,Z1035⟩,⟨(R u100 Z1800 100),Z6410,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2617 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3719,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1205,(R (R Z5704 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u109 Z2115 109),(R Z6540 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2836 u103 103),Z7548,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4916 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1389,Z6022,Z1389,Z1389⟩,⟨(R u100 Z2273 100),Z6684,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3009 60),Z7825,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5006 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1506 29),(R Z6204 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),Z7165,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z1095,(R (R Z5309 u63 63) u127 127),Z1095,Z1095⟩,⟨(R u100 Z1868 100),Z6442,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2708 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3763,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u93 Z1286 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2166,(R Z6572 u104 104),Z2166,Z2166⟩,⟨(R Z2862 u64 64),Z7625,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4937 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z6072 u104 104),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R Z6794 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R Z958 u17 17),(R (R Z5045 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u29 Z1554 29),Z6260,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),(R Z7308 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3368⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3458,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z992,(R (R Z5101 u63 63) u127 127),Z992,Z992⟩,⟨(R Z1631 u64 64),(R Z6340 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R (R Z5407 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,(R Z6480 u88 88),Z1957,Z1957⟩,⟨Z2764,(R Z7507 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z466,Z3831,Z466,Z466⟩,⟨Z1343,Z5962,Z1343,Z1343⟩,⟨Z2199,(R Z6616 u104 104),Z2199,Z2199⟩,⟨Z2946,(R Z7682 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z4965 u12 12) u63 63) u76 76) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1470 29),Z6130,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z7032,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3500,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,Z5181,Z1008,Z1008⟩,⟨(R u100 Z1749 100),(R Z6371 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),(R Z7437 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3684,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1187,(R (R Z5505 u63 63) u127 127),Z1187,Z1187⟩,⟨(R u39 Z2001 39),Z6512,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2785,Z7536,Z2785,Z2785⟩⟩,⟨⟨(R Z507 u76 76),Z3879,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1365,(R Z5998 u104 104),Z1365,Z1365⟩,⟨Z2238,Z6662,Z2238,Z2238⟩,⟨Z2991,(R Z7781 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z776,(R (R Z4987 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1494 93),Z6178,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7087 u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1039,(R (R Z5246 u63 63) u127 127),Z1039,Z1039⟩,⟨(R u100 Z1847 100),(R Z6418 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2651 u36 36),(R (R Z7464 u80 80) u104 104),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u39 Z320 39),Z3729,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1212,Z5734,Z1212,Z1212⟩,⟨(R Z2133 u97 97),Z6548,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2840,Z7559,Z2840,Z2840⟩⟩,⟨⟨Z554,(R (R Z4921 u12 12) u76 76),Z554,Z554⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7833,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z922,(R (R (R (R Z5011 u12 12) u63 63) u76 76) u127 127),Z922,Z922⟩,⟨(R u29 Z1510 29),Z6214,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2461 u64 64),(R Z7203 u88 88),(R Z2461 u64 64),(R Z2461 u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3589,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1111,Z5336,Z1111,Z1111⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6450 u88 88),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2726 113),(R (R Z7485 u64 64) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3773,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1299 93),Z5843,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,Z6582,Z2177,Z2177⟩,⟨Z2867,(R Z7637 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4943 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,Z6082,Z1418,Z1418⟩,⟨(R u109 Z2321 109),(R Z6806 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z967,(R (R Z5052 u12 12) u76 76),Z967,Z967⟩,⟨(R u29 Z1565 29),Z6274,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2512 113),(R Z7341 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,Z5066,Z972,Z972⟩,⟨(R u93 Z1590 93),(R (R Z6302 u80 80) u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),(R Z7382 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3596,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1119,Z5368,Z1119,Z1119⟩,⟨Z1925,(R Z6460 u88 88),Z1925,Z1925⟩,⟨Z2742,Z7492,Z2742,Z2742⟩⟩,⟨⟨(R u1 Z420 1),Z3797,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1323,(R (R Z5852 u63 63) u127 127),Z1323,Z1323⟩,⟨Z2183,Z6592,Z2183,Z2183⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7665 u88 88) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z682,(R (R Z4950 u12 12) u76 76),Z682,Z682⟩,⟨(R u60 Z1431 60),Z6096,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2326 109),Z6876,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z5141,Z997,Z997⟩,⟨(R Z1654 u88 88),(R (R Z6346 u64 64) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R Z7419 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z265,Z3644,Z265,Z265⟩,⟨Z1151,(R (R Z5430 u63 63) u127 127),Z1151,Z1151⟩,⟨(R Z1972 u104 104),(R (R Z6490 u64 64) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2773,Z7513,Z2773,Z2773⟩⟩,⟨⟨(R Z481 u12 12),Z3860,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1348,Z5974,Z1348,Z1348⟩,⟨Z2220,Z6632,Z2220,Z2220⟩,⟨Z2956,(R Z7710 u104 104),Z2956,Z2956⟩⟩,⟨⟨Z729,(R (R Z4972 u12 12) u76 76),Z729,Z729⟩,⟨(R u29 Z1483 29),(R Z6140 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R (R Z7070 u80 80) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3202⟩⟩,⟨⟨⟨Z87,Z3527,Z87,Z87⟩,⟨Z1019,(R (R Z5192 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1756,Z6386,Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R (R Z7445 u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3692,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1195 u88 88),(R (R Z5586 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6524,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u39 Z2797 39),(R Z7541 u104 104),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z512,(R (R Z4907 u12 12) u76 76),Z512,Z512⟩,⟨Z1376,Z6008,Z1376,Z1376⟩,⟨Z2243,Z6674,Z2243,Z2243⟩,⟨(R Z2996 u124 124),(R Z7804 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R (R Z4995 u12 12) u76 76),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u93 Z1499 93),Z6190,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),Z7092,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1056 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1858 100),Z6428,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u100 Z2670 100),(R Z7470 u80 80),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u72 Z332 72),Z3741,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1224 u8 8),Z5748,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2151,Z6558,Z2151,Z2151⟩,⟨Z2847,(R Z7572 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4928 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1404,(R Z6056 u88 88),Z1404,Z1404⟩,⟨(R u45 Z2309 45),(R Z6780 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3051 u127 127),Z7846,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z931 u81 81),(R (R (R (R Z5028 u12 12) u63 63) u76 76) u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1531 93),Z6224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z7285,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3422,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z983 u81 81),Z5081,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1606,(R (R Z6318 u80 80) u104 104),Z1606,Z1606⟩,⟨(R u49 Z2528 49),(R Z7398 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z3616,Z194,Z194⟩,⟨Z1131,Z5385,Z1131,Z1131⟩,⟨Z1937,(R Z6468 u88 88),Z1937,Z1937⟩,⟨Z2749,(R Z7500 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z441 65),Z3816,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,(R (R Z5871 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2187,(R Z6600 u64 64),Z2187,Z2187⟩,⟨(R u49 Z2895 49),(R Z7674 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z693,(R (R Z4954 u12 12) u76 76),Z693,Z693⟩,⟨Z1444,Z6116,Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z6944 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3472,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1001,(R (R Z5147 u63 63) u127 127),Z1001,Z1001⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6356 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R Z7427 u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3651,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1158,Z5477,Z1158,Z1158⟩,⟨(R u39 Z1978 39),Z6498,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2777,(R Z7523 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,⟨Z1353,(R Z5984 u88 88),Z1353,Z1353⟩,⟨Z2225,Z6640,Z2225,Z2225⟩,⟨(R u60 Z2962 60),Z7716,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z750,(R (R Z4977 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1487 93),Z6150,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z7080 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1029,Z5199,Z1029,Z1029⟩,⟨(R u39 Z1783 39),(R Z6402 u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2614 113),(R (R Z7453 u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z298,Z3713,Z298,Z298⟩,⟨(R Z1199 u88 88),(R (R Z5646 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2090 45),Z6534,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2820,(R (R Z7545 u64 64) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z530,(R (R Z4912 u12 12) u76 76),Z530,Z530⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨(R (R Z2264 u12 12) u36 36),Z6681,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u60 Z3003 60),(R Z7813 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z883,(R (R (R (R Z5001 u12 12) u63 63) u76 76) u127 127),Z883,Z883⟩,⟨(R u29 Z1503 29),Z6198,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2446,(R (R Z7117 u64 64) u88 88),Z2446,Z2446⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5299,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6436,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2682 49),(R Z7475 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3760,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1255 29),Z5798,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R Z6566 u64 64),Z2156,Z2156⟩,⟨Z2856,Z7612,Z2856,Z2856⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4933 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1409,Z6064,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R Z6787 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u60 Z3060 60)⟩,⟨⟨Z936,(R (R (R (R Z5041 u12 12) u63 63) u76 76) u127 127),Z936,Z936⟩,⟨(R u93 Z1535 93),Z6254,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z7300 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u81 81),Z5088,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1628 u64 64),(R Z6328 u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7403 u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),Z5399,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,(R Z6476 u88 88),Z1948,Z1948⟩,⟨Z2757,(R (R Z7504 u88 88) u104 104),Z2757,Z2757⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨Z1336,Z5956,Z1336,Z1336⟩,⟨Z2194,(R Z6610 u104 104),Z2194,Z2194⟩,⟨(R u113 Z2928 113),(R Z7678 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,(R (R Z4960 u12 12) u76 76),Z714,Z714⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6124 u88 88),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R Z6975 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z5174,Z1005,Z1005⟩,⟨(R (R Z1734 u33 33) u36 36),Z6368,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u49 Z2586 49),(R (R Z7432 u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3679,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1169,Z5497,Z1169,Z1169⟩,⟨(R u39 Z1987 39),Z6506,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2782,Z7533,Z2782,Z2782⟩⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,⟨Z1358,Z5992,Z1358,Z1358⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,⟨Z2982,Z7730,Z2982,Z2982⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4982 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1491 93),Z6160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z7084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),Z5218,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1801 100),Z6412,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2626,(R (R Z7461 u80 80) u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u39 Z316 39),Z3722,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1206,(R (R Z5707 u63 63) u127 127),Z1206,Z1206⟩,⟨(R u109 Z2116 109),Z6542,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7549,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4917 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1390,Z6024,Z1390,Z1390⟩,⟨(R u100 Z2279 100),Z6690,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3015,Z7830,Z3015,Z3015⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z5007 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1507 29),Z6208,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2458 u64 64),(R Z7169 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3328⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3582,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1096,(R (R Z5312 u63 63) u127 127),Z1096,Z1096⟩,⟨(R (R u100 Z1869 100) u104 104),Z6444,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2713 113),(R Z7481 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3764,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1287 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,Z6576,Z2171,Z2171⟩,⟨(R Z2864 u64 64),Z7628,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4939 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,Z6074,Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z6798 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z959 u17 17),(R (R (R (R Z5046 u12 12) u63 63) u76 76) u127 127),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1555 29),(R Z6262 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7311,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3370⟩⟩⟩,⟨⟨⟨⟨Z35,Z3460,Z35,Z35⟩,⟨Z993,Z5113,Z993,Z993⟩,⟨(R Z1632 u64 64),(R Z6341 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z7411 u80 80) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨Z1146,Z5408,Z1146,Z1146⟩,⟨Z1960,(R Z6481 u88 88),Z1960,Z1960⟩,⟨Z2768,(R Z7508 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z476,Z3835,Z476,Z476⟩,⟨Z1344,Z5964,Z1344,Z1344⟩,⟨Z2204,(R Z6620 u104 104),Z2204,Z2204⟩,⟨(R u60 Z2947 60),(R Z7683 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4966 u12 12) u76 76),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1471 29),Z6132,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2339 45),Z7039,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z5185,Z1009,Z1009⟩,⟨(R u100 Z1751 100),(R Z6372 u104 104),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2590 49),(R Z7438 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3688,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1191,(R (R Z5508 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u39 Z2032 39),Z6514,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2786,Z7537,Z2786,Z2786⟩⟩,⟨⟨(R Z508 u76 76),Z3881,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1368,(R Z6000 u104 104),Z1368,Z1368⟩,⟨Z2239,Z6664,Z2239,Z2239⟩,⟨Z2992,Z7789,Z2992,Z2992⟩⟩,⟨⟨Z780,(R (R Z4989 u12 12) u76 76),Z780,Z780⟩,⟨(R u93 Z1495 93),Z6182,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z7088,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z5247,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1848 100),(R Z6420 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2660 100),(R (R Z7466 u80 80) u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R Z321 u8 8),Z3733,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1214,Z5736,Z1214,Z1214⟩,⟨Z2136,Z6550,Z2136,Z2136⟩,⟨Z2841,Z7562,Z2841,Z2841⟩⟩,⟨⟨Z555,(R (R Z4922 u12 12) u76 76),Z555,Z555⟩,⟨Z1395,Z6036,Z1395,Z1395⟩,⟨(R u45 Z2302 45),(R Z6698 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7835,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z926,(R (R Z5022 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1527 93),Z6216,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,Z7206,Z2467,Z2467⟩,Z3339⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3591,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1114,(R (R Z5351 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R Z6452 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z7486 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨(R Z1304 u81 81),Z5845,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,Z6584,Z2178,Z2178⟩,⟨Z2868,(R Z7641 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4945 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),Z6084,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2322 109),(R Z6817 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z968,(R (R (R (R Z5053 u12 12) u63 63) u76 76) u127 127),Z968,Z968⟩,⟨(R u29 Z1567 29),Z6278,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z7351,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z979,Z5067,Z979,Z979⟩,⟨(R u93 Z1591 93),(R Z6312 u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z7390,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3613,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1121,Z5371,Z1121,Z1121⟩,⟨Z1930,(R (R Z6462 u88 88) u104 104),Z1930,Z1930⟩,⟨Z2744,(R Z7493 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z429,Z3799,Z429,Z429⟩,⟨Z1327,(R (R Z5856 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2184,Z6594,Z2184,Z2184⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7667 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z684,(R (R (R (R Z4951 u12 12) u63 63) u76 76) u127 127),Z684,Z684⟩,⟨(R Z1434 u12 12),(R Z6100 u64 64),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2328 109),(R Z6936 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3469,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z5142,Z998,Z998⟩,⟨(R Z1655 u80 80),(R (R Z6348 u64 64) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R Z7421 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3645,Z267,Z267⟩,⟨Z1153,(R (R Z5453 u63 63) u127 127),Z1153,Z1153⟩,⟨(R Z1973 u104 104),(R (R Z6492 u64 64) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2774,(R Z7514 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R Z483 u12 12),Z3861,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨Z2221,Z6634,Z2221,Z2221⟩,⟨(R u60 Z2958 60),(R (R Z7711 u64 64) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z746,(R (R Z4973 u12 12) u76 76),Z746,Z746⟩,⟨(R u93 Z1484 93),Z6144,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R (R Z7074 u80 80) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3205⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨Z1023,Z5194,Z1023,Z1023⟩,⟨(R Z1763 u97 97),Z6390,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),(R Z7448 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z3706,Z290,Z290⟩,⟨(R Z1196 u88 88),(R (R Z5597 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6528,Z2083,Z2083⟩,⟨(R u39 Z2803 39),(R Z7542 u104 104),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z524,(R (R Z4908 u12 12) u76 76),Z524,Z524⟩,⟨Z1377,Z6010,Z1377,Z1377⟩,⟨(R u60 Z2245 60),Z6676,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2998 u124 124),(R Z7808 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),(R (R Z4996 u12 12) u76 76),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨Z1500,Z6192,Z1500,Z1500⟩,⟨(R (R Z2433 u103 103) u127 127),Z7093,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5280,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1859 100),Z6430,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2673 100),(R Z7471 u80 80),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u72 Z334 72),Z3756,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1226 u8 8),(R (R Z5749 u63 63) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2152,Z6560,Z2152,Z2152⟩,⟨Z2850,(R Z7576 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4930 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1406,Z6058,Z1406,Z1406⟩,⟨(R u45 Z2310 45),(R (R Z6781 u80 80) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3054 60),(R Z7848 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5036 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1532 93),Z6228,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7291 u64 64),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),Z5083,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1620,(R (R Z6320 u80 80) u104 104),Z1620,Z1620⟩,⟨(R u49 Z2529 49),(R (R Z7399 u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,Z5386,Z1138,Z1138⟩,⟨Z1940,(R Z6470 u88 88),Z1940,Z1940⟩,⟨Z2750,(R Z7501 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1331,(R Z5907 u88 88),Z1331,Z1331⟩,⟨Z2188,(R Z6604 u104 104),Z2188,Z2188⟩,⟨Z2916,(R Z7675 u88 88),Z2916,Z2916⟩⟩,⟨⟨Z694,(R (R Z4955 u12 12) u76 76),Z694,Z694⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R u45 Z2332 45),(R Z6947 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z5161,Z1002,Z1002⟩,⟨Z1712,Z6358,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R (R Z7428 u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3672,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1160,(R (R Z5480 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u39 Z1982 39),Z6500,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2778,Z7524,Z2778,Z2778⟩⟩,⟨⟨Z495,Z3873,Z495,Z495⟩,⟨Z1354,Z5986,Z1354,Z1354⟩,⟨Z2229,Z6644,Z2229,Z2229⟩,⟨Z2965,Z7720,Z2965,Z2965⟩⟩,⟨⟨Z767,(R (R (R (R Z4978 u12 12) u63 63) u76 76) u127 127),Z767,Z767⟩,⟨(R u93 Z1488 93),Z6152,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R Z7081 u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1030,Z5203,Z1030,Z1030⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6404 u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2615 113),(R Z7454 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3715,Z300,Z300⟩,⟨Z1202,(R (R Z5649 u63 63) u127 127),Z1202,Z1202⟩,⟨(R Z2107 u33 33),Z6536,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7546,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z531,(R (R Z4914 u12 12) u76 76),Z531,Z531⟩,⟨Z1385,Z6018,Z1385,Z1385⟩,⟨Z2269,Z6682,Z2269,Z2269⟩,⟨(R u60 Z3007 60),Z7820,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z894,(R (R Z5003 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1504 29),Z6200,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2450,Z7152,Z2450,Z2450⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6438,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2687 49),(R Z7476 u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3761,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1278 u17 17),Z5800,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2157,(R Z6568 u64 64),Z2157,Z2157⟩,⟨Z2859,(R Z7617 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z564,(R (R Z4935 u12 12) u76 76),Z564,Z564⟩,⟨Z1410,Z6066,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R Z6791 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3061 60)⟩,⟨⟨Z941,(R (R Z5042 u12 12) u76 76),Z941,Z941⟩,⟨(R u93 Z1536 93),Z6256,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),(R Z7305 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3365⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5098,Z989,Z989⟩,⟨(R Z1629 u64 64),(R Z6334 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R Z7405 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z5401,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R Z6478 u88 88),Z1949,Z1949⟩,⟨Z2762,(R Z7505 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨Z1337,Z5958,Z1337,Z1337⟩,⟨Z2197,(R Z6612 u104 104),Z2197,Z2197⟩,⟨(R u113 Z2933 113),(R Z7680 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,(R (R Z4962 u12 12) u76 76),Z715,Z715⟩,⟨(R (R Z1465 u76 76) u124 124),Z6126,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2336 45),Z7017,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,Z5176,Z1006,Z1006⟩,⟨(R (R Z1735 u33 33) u36 36),(R Z6369 u104 104),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u49 Z2587 49),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,Z3680,Z281,Z281⟩,⟨Z1172,(R (R Z5498 u63 63) u127 127),Z1172,Z1172⟩,⟨(R u39 Z1996 39),Z6508,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2783,Z7534,Z2783,Z2783⟩⟩,⟨⟨Z505,Z3877,Z505,Z505⟩,⟨Z1360,Z5994,Z1360,Z1360⟩,⟨Z2236,Z6658,Z2236,Z2236⟩,⟨Z2989,(R Z7732 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4984 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1492 93),Z6164,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7085,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1037 u88 88),(R (R Z5221 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6414,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2628,(R (R Z7462 u80 80) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z317,Z3725,Z317,Z317⟩,⟨Z1208,Z5721,Z1208,Z1208⟩,⟨(R u109 Z2122 109),Z6544,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7553,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z550,(R (R Z4919 u12 12) u76 76),Z550,Z550⟩,⟨Z1391,(R Z6026 u64 64),Z1391,Z1391⟩,⟨(R (R Z2291 u76 76) u124 124),Z6692,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,(R Z7831 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z920,(R (R Z5008 u12 12) u76 76),Z920,Z920⟩,⟨(R u29 Z1508 29),Z6210,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2459 u64 64),(R Z7200 u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3585,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1107,Z5328,Z1107,Z1107⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6446 u64 64),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3765,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1292 93),Z5839,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6578,Z2175,Z2175⟩,⟨(R Z2865 u64 64),(R Z7629 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4940 u12 12) u76 76),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1414,Z6076,Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6802,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z960 u17 17),(R (R Z5047 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1556 29),Z6270,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z7312 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z994,Z5125,Z994,Z994⟩,⟨Z1639,(R Z6342 u80 80),Z1639,Z1639⟩,⟨(R u113 Z2553 113),(R (R Z7415 u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R Z1147 u88 88),(R (R Z5411 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1967,(R Z6482 u88 88),Z1967,Z1967⟩,⟨Z2769,(R Z7509 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z477,Z3837,Z477,Z477⟩,⟨Z1345,Z5966,Z1345,Z1345⟩,⟨Z2209,(R Z6622 u104 104),Z2209,Z2209⟩,⟨(R u60 Z2949 60),(R (R Z7684 u64 64) u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4967 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1473 29),Z6134,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z7054,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3196⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1013,(R (R Z5186 u63 63) u127 127),Z1013,Z1013⟩,⟨(R u100 Z1752 100),Z6374,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2591 49),(R Z7441 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3689,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1192,(R (R Z5541 u63 63) u127 127),Z1192,Z1192⟩,⟨(R u39 Z2033 39),Z6516,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2787,(R Z7538 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4904 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1369,Z6002,Z1369,Z1369⟩,⟨Z2240,Z6666,Z2240,Z2240⟩,⟨(R Z2993 u124 124),Z7792,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z781,(R (R (R (R Z4990 u12 12) u63 63) u76 76) u127 127),Z781,Z781⟩,⟨(R u93 Z1496 93),Z6184,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7089,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1852 100),Z6422,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2661,(R (R (R Z7467 u64 64) u80 80) u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u72 Z328 72),Z3737,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1216,(R (R Z5737 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2145,Z6552,Z2145,Z2145⟩,⟨Z2843,(R Z7567 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z556,(R (R Z4923 u12 12) u76 76),Z556,Z556⟩,⟨Z1396,Z6046,Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R Z6700 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7838,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z927,(R (R Z5023 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1528 93),Z6218,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,(R Z7207 u104 104),Z2473,Z2473⟩,Z3351⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3593,(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1116,Z5352,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R Z6454 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z7487 u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5846 u63 63) u127 127),Z1307,Z1307⟩,⟨Z2180,Z6586,Z2180,Z2180⟩,⟨Z2871,(R (R Z7661 u88 88) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4946 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1422 60),Z6088,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2323 109),(R Z6823 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u60 Z3076 60)⟩,⟨⟨Z969,(R (R (R (R Z5056 u12 12) u63 63) u76 76) u127 127),Z969,Z969⟩,⟨(R u93 Z1580 93),Z6284,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7360,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨(R u93 Z1593 93),(R Z6314 u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z7393,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3614,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1127,Z5383,Z1127,Z1127⟩,⟨Z1935,(R (R Z6464 u88 88) u104 104),Z1935,Z1935⟩,⟨Z2747,Z7494,Z2747,Z2747⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1328,(R (R Z5859 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2185,Z6596,Z2185,Z2185⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7668 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z685,(R (R Z4952 u12 12) u76 76),Z685,Z685⟩,⟨Z1440,Z6102,Z1440,Z1440⟩,⟨Z2329,(R (R Z6938 u80 80) u104 104),Z2329,Z2329⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3470,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5144,Z999,Z999⟩,⟨(R (R Z1656 u80 80) u88 88),Z6350,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3647,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1154,Z5458,Z1154,Z1154⟩,⟨(R Z1974 u104 104),Z6494,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2775,Z7519,Z2775,Z2775⟩⟩,⟨⟨(R Z485 u12 12),Z3864,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1351,Z5980,Z1351,Z1351⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,⟨(R u60 Z2959 60),Z7712,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z747,(R (R Z4974 u12 12) u76 76),Z747,Z747⟩,⟨(R u93 Z1485 93),Z6146,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),(R Z7075 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1024,Z5196,Z1024,Z1024⟩,⟨Z1765,Z6394,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z7451 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨(R Z1197 u88 88),Z5633,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6530 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2809 u63 63),(R Z7543 u104 104),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z525,(R (R Z4909 u12 12) u76 76),Z525,Z525⟩,⟨Z1380,Z6012,Z1380,Z1380⟩,⟨(R u60 Z2248 60),Z6678,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,(R Z7809 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R (R Z4998 u12 12) u76 76),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u29 Z1501 29),Z6194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,(R Z7094 u64 64),Z2435,Z2435⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3568,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z5296,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1860 100),Z6432,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2676 u124 124),(R Z7472 u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z340,Z3758,Z340,Z340⟩,⟨(R Z1227 u8 8),(R (R Z5752 u63 63) u127 127),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2154,Z6562,Z2154,Z2154⟩,⟨Z2852,(R (R Z7577 u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4931 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1407,Z6060,Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R (R Z6785 u80 80) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z933 u81 81),(R (R Z5038 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1533 93),Z6238,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7298 u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z985 u81 81),Z5084,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1623,(R Z6324 u80 80),Z1623,Z1623⟩,⟨(R u49 Z2530 49),(R Z7400 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z218,Z3618,Z218,Z218⟩,⟨Z1139,Z5388,Z1139,Z1139⟩,⟨Z1943,(R Z6472 u88 88),Z1943,Z1943⟩,⟨Z2751,(R Z7502 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5935,Z1333,Z1333⟩,⟨Z2189,(R Z6606 u104 104),Z2189,Z2189⟩,⟨(R u113 Z2921 113),(R Z7676 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z695,(R (R Z4957 u12 12) u76 76),Z695,Z695⟩,⟨(R (R Z1462 u76 76) u124 124),Z6120,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),(R Z6951 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z5163,Z1003,Z1003⟩,⟨Z1729,Z6362,Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R (R Z7429 u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3675,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1165,Z5490,Z1165,Z1165⟩,⟨(R u39 Z1983 39),(R Z6502 u104 104),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2780,(R Z7531 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z502,Z3874,Z502,Z502⟩,⟨Z1355,Z5988,Z1355,Z1355⟩,⟨Z2232,Z6648,Z2232,Z2232⟩,⟨Z2978,Z7721,Z2978,Z2978⟩⟩,⟨⟨Z768,(R (R Z4979 u12 12) u76 76),Z768,Z768⟩,⟨(R u93 Z1489 93),Z6154,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z7082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1031,(R (R Z5207 u63 63) u127 127),Z1031,Z1031⟩,⟨(R u100 Z1799 100),Z6408,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2616 113),(R Z7459 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3716,Z314,Z314⟩,⟨Z1203,(R (R Z5652 u63 63) u127 127),Z1203,Z1203⟩,⟨(R u109 Z2110 109),(R Z6538 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2835 u127 127),Z7547,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4915 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1388,Z6020,Z1388,Z1388⟩,⟨(R u100 Z2270 100),Z6683,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3008 60),Z7821,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z5005 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1505 29),(R Z6202 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2453,Z7156,Z2453,Z2453⟩,Z3326⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨(R Z1091 u81 81),(R (R Z5306 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6440,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2688 49),(R Z7477 u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3762,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R (R Z5801 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R Z6570 u104 104),Z2159,Z2159⟩,⟨(R Z2861 u64 64),(R Z7622 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z618,(R (R (R (R Z4936 u12 12) u63 63) u76 76) u127 127),Z618,Z618⟩,⟨Z1411,Z6068,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z957 u17 17),(R (R Z5043 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7306 u64 64) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,Z5100,Z990,Z990⟩,⟨(R Z1630 u64 64),(R Z6338 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u113 Z2550 113),(R Z7409 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5404,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,(R Z6479 u88 88),Z1956,Z1956⟩,⟨Z2763,(R Z7506 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,⟨Z1342,Z5960,Z1342,Z1342⟩,⟨Z2198,(R Z6614 u104 104),Z2198,Z2198⟩,⟨Z2942,(R (R Z7681 u64 64) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4964 u12 12) u76 76),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1468 29),Z6128,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),Z7029,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3498,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1007,(R (R Z5177 u63 63) u127 127),Z1007,Z1007⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6370 u104 104),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2588 49),(R (R Z7436 u80 80) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z282,Z3682,Z282,Z282⟩,⟨Z1186,(R (R Z5502 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u39 Z1998 39),Z6510,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2784,Z7535,Z2784,Z2784⟩⟩,⟨⟨(R Z506 u76 76),Z3878,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1362,Z5996,Z1362,Z1362⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨Z2990,Z7761,Z2990,Z2990⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4985 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1493 93),(R Z6174 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z7086,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3543,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1038 u88 88),Z5231,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1846 100),Z6416,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u60 Z2646 60),(R (R Z7463 u80 80) u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u39 Z318 39),Z3726,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1210,(R (R Z5724 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u109 Z2128 109),Z6546,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7556 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z551,(R (R (R (R Z4920 u12 12) u63 63) u76 76) u127 127),Z551,Z551⟩,⟨Z1393,(R Z6028 u64 64),Z1393,Z1393⟩,⟨(R u45 Z2297 45),Z6694,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,(R Z7832 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z921,(R (R Z5010 u12 12) u76 76),Z921,Z921⟩,⟨(R u29 Z1509 29),Z6212,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2460 u64 64),(R (R Z7201 u64 64) u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,Z3335⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3586,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z5334,Z1108,Z1108⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6448 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),(R Z7484 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3767,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1293 93),Z5841,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨(R Z2866 u64 64),(R Z7636 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4941 u12 12) u76 76),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u60 Z1417 60),Z6080,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R Z6805 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z5050 u12 12) u63 63) u76 76) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1564 29),Z6272,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2511 113),Z7318,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3463,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z995,(R (R Z5126 u63 63) u127 127),Z995,Z995⟩,⟨Z1645,(R Z6343 u80 80),Z1645,Z1645⟩,⟨(R u113 Z2554 113),(R Z7416 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z255,Z3641,Z255,Z255⟩,⟨Z1148,(R (R Z5414 u63 63) u127 127),Z1148,Z1148⟩,⟨Z1969,(R Z6484 u88 88),Z1969,Z1969⟩,⟨Z2771,(R Z7510 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z478,Z3854,Z478,Z478⟩,⟨Z1346,Z5968,Z1346,Z1346⟩,⟨Z2212,(R Z6624 u104 104),Z2212,Z2212⟩,⟨(R u60 Z2950 60),(R Z7705 u104 104),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z722,(R (R Z4968 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1474 29),Z6136,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),(R Z7068 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,Z5188,Z1017,Z1017⟩,⟨(R u100 Z1753 100),Z6378,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2602 113),(R Z7442 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3690,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1193,Z5555,Z1193,Z1193⟩,⟨(R u39 Z2038 39),Z6518,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u39 Z2790 39),(R Z7539 u104 104),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z510,(R (R Z4905 u12 12) u76 76),Z510,Z510⟩,⟨Z1370,Z6004,Z1370,Z1370⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨(R Z2994 u124 124),(R (R Z7802 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z787,(R (R Z4991 u12 12) u76 76),Z787,Z787⟩,⟨(R u93 Z1497 93),(R Z6186 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z7090,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,Z5262,Z1042,Z1042⟩,⟨(R u100 Z1853 100),Z6424,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2664 100),(R Z7468 u80 80),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u72 Z329 72),Z3738,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1219,Z5739,Z1219,Z1219⟩,⟨Z2146,Z6554,Z2146,Z2146⟩,⟨Z2844,(R (R Z7570 u88 88) u104 104),Z2844,Z2844⟩⟩,⟨⟨Z557,(R (R Z4924 u12 12) u76 76),Z557,Z557⟩,⟨Z1400,Z6052,Z1400,Z1400⟩,⟨(R u45 Z2305 45),Z6704,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3049 u124 124),Z7840,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z928,(R (R Z5025 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1529 93),Z6220,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2482 u104 104),(R Z7235 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3352⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3594,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1117,Z5359,Z1117,Z1117⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6456 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2737,(R (R Z7488 u64 64) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,Z5848,Z1321,Z1321⟩,⟨Z2181,Z6588,Z2181,Z2181⟩,⟨Z2877,(R (R Z7662 u88 88) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4947 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1426 60),Z6090,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2324 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z970,Z5057,Z970,Z970⟩,⟨(R u93 Z1581 93),(R Z6294 u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z7377,Z2522,Z2522⟩,Z3408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35802 ok35802)
