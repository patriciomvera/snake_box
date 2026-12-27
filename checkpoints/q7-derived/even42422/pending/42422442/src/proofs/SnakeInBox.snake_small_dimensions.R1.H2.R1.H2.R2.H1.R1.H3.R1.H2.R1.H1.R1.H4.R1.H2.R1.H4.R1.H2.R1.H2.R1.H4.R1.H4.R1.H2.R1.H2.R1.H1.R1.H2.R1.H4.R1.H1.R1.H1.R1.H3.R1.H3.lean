import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33124 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 9076870022348193775636) (lf 57349)) (node (lf 86441664369572614550798350) (lf 105563317403672) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115624304824) (lf 138551351427118) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 137999849914406) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342520455) (lf 107212853329948) (lf 130849266237472) (lf 11342520455)) (node (lf 128105521160329) (lf 1008905283046899740) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 1080980471015964726) (lf 7449747535) (lf 7449747535)) (node (lf 132507124990184) (lf 1071986464089030764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220629) (lf 107214061289518) (lf 118753161936944) (lf 1220629)) (node (lf 12282405043) (lf 7822239229252087496734) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 1080981572540874836) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 974959) (lf 1107960283043233800) (lf 974959) (lf 974959))) (node (node (lf 1253401) (lf 5829873772398985314328) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 16913006760) (lf 3825639449) (lf 3825639449)) (node (lf 6376054815) (lf 1062934733740933134) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 9002749776382260445198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3244397) (lf 7969732112650693017622) (lf 1597579)) (node (lf 1466531) (lf 1080976070956122136) (lf 1466531) (lf 1466531)) (node (lf 6912925769) (lf 138554572652590) (lf 6912925769) (lf 6912925769)) (node (lf 16040960235) (lf 138003205521456) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 107212987498526) (lf 1108019656671526944) (lf 42334217805837)) (node (lf 59926403964965) (lf 85767142047772) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948557) (lf 123158994092108) (lf 16174948557) (lf 16174948557)) (node (lf 139104664461493) (lf 7674512142180183867400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108525703317) (lf 138550546030644) (lf 936849882932084792) (lf 117108525703317)) (node (lf 93091568025196665124454420) (lf 123155906101278) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509781) (lf 828747552714588168) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 6124985642184786214924) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846101) (lf 711652309242986520) (lf 48932092846101) (lf 48932092846101)) (node (lf 864792845495894168) (lf 131955758006358) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 827427) (lf 1071941933398343700) (lf 827427) (lf 827427)) (node (lf 3424567) (lf 9076870019049658892302) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 9002983967960930648086) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 864778000342958108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 138550545285172) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091621) (lf 114359611818052) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171471) (lf 112163273637964) (lf 8560118002699601379364) (lf 1171471)) (node (lf 846771849111306380) (lf 131956428996636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 46734814781461) (lf 16913268928) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259766) (lf 74770012176392) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 30238650343447) (lf 15033958435) (lf 1062963868517138500) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 1135024764445442078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 698139315498287116) (lf 1827037) (lf 1827037)) (node (lf 3162391) (lf 1044912086343778316) (lf 3162391) (lf 3162391))) (node (node (lf 119307280490633) (lf 7527046284777389129752) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 105564659580972) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1130537656955863062) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 1107966880112705556) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 123156242300952) (lf 1071947978161569824) (lf 319495)) (node (lf 127005338427527) (lf 6715389547731715719196) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551661581) (lf 123158188703798) (lf 59928551661581) (lf 59928551661581)) (node (lf 61030076637231) (lf 1130531063778312272) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14026924169) (lf 963864889196724268) (lf 972868784883105830) (lf 14026924169)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 990910679573217428) (lf 16913268808) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958521) (lf 74771354484744) (lf 958521) (lf 958521))) (node (node (lf 100615985504407) (lf 16107462734) (lf 8781623070961850581072) (lf 100615985504407)) (node (lf 135802102669479) (lf 98967321378868) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 1098963530625744908) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 738668406630514702) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 810731500642664472) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 131956429127724) (lf 16980091053) (lf 16980091053)) (node (lf 15906676901) (lf 135247849324571) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 7969822183543728963604) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490139) (lf 828744798566613014) (lf 9518673074317735018500)) (node (lf 999886538786652302) (lf 963875883574804504) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953567416) (lf 131953072865326) (lf 12953567416) (lf 12953567416)) (node (lf 132506789404841) (lf 1044926383417786406) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001325701) (lf 131952335355932) (lf 1071971067906097184) (lf 92919001325701)) (node (lf 1044936279962468488) (lf 819740898920677404) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5302214671) (lf 131956429209654) (lf 5302214671) (lf 5302214671)) (node (lf 1990771) (lf 1130538762238869612) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 138551552753710) (lf 135247849619504) (lf 46731190542357)) (node (lf 16308953267) (lf 105563720056862) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951382) (lf 138554572980310) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))) (node (node (lf 48929945346069) (lf 702645109988229144) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974297) (lf 117659019165768) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 1130485979774369812) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 972855590743572494) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1107967979624464406) (lf 1089541)) (node (lf 10773348923200854310916) (lf 123155503497240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387799558) (lf 1080963978207084596) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 15772246187) (lf 130852286480432) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537246859) (lf 138549405138974) (lf 7969741127546529169444) (lf 10537246859)) (node (lf 59926672416781) (lf 138548934672412) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 117660629778510) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513849524) (lf 6051207670890045292552) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626117) (lf 963870386754863158) (lf 1098979471933341752) (lf 99516339626117)) (node (lf 134702322573477) (lf 1080976071358775326) (lf 134702322573477) (lf 134702322573477)) (node (lf 123159866687700) (lf 936833943771676680) (lf 123159866687700) (lf 123159866687700)) (node (lf 3490059) (lf 9002677717688710758412) (lf 3490059) (lf 3490059))) (node (node (lf 48932092846089) (lf 1080950782188306456) (lf 48932092846089) (lf 48932092846089)) (node (lf 11584834534455200006170) (lf 16913399976) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1925349) (lf 1130494776001740822) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 8559964871516177481748) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074183301) (lf 734173610880778264) (lf 9076897045045469675542) (lf 11074183301)) (node (lf 10847144912193109418018) (lf 1080950782456741916) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259970569) (lf 138550545334324) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 127553751547972) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 16912810147) (lf 1071946878650187812) (lf 43433863667727)) (node (lf 1062952877763625100) (lf 783718704742776862) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 138552155930696) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 972852292208558088) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47830836371475) (lf 16107724992) (lf 1044953867785797700) (lf 47830836371475)) (node (lf 31339772698647) (lf 783720904437121068) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 747682759690207244) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 8560262104693537964044) (lf 3424537) (lf 3424537))) (node (node (lf 972861642219094152) (lf 1080958478769815576) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 138551351410732) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 91269867290656) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 7674584206371291693076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 138549405089816) (lf 130849266073632) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 7822194192156302082076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 963870381587365942) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 1098992666072973339) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114358739894408) (lf 131954482970668) (lf 1044926379994939430) (lf 114358739894408)) (node (lf 855780147877691534) (lf 7822203200455068467230) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269854716052) (lf 1008922878454431820) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 860249) (lf 1107960283043069960) (lf 860249) (lf 860249))) (node (node (lf 100615985488019) (lf 123159530725460) (lf 9076861048134287851600) (lf 100615985488019)) (node (lf 105015642742935) (lf 105565331456054) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 738675560569667598) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 972855590743441422) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 7896017195049270280216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309023) (lf 1080962878292787246) (lf 4228309023) (lf 4228309023)) (node (lf 860263) (lf 90170355744804) (lf 860263) (lf 860263)) (node (lf 3244369) (lf 936830091722784788) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1044917583901622294) (lf 1335429)) (node (lf 18144022470681) (lf 83568118792216) (lf 18144022470681) (lf 18144022470681)) (node (lf 46734412161093) (lf 963865983540903982) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461608) (lf 1130534359494672422) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739467) (lf 107213659291678) (lf 1071975465952673824) (lf 1006739467)) (node (lf 11745468587) (lf 1080963976596471836) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 12885540936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 98966985834548) (lf 1044953867785797680) (lf 86321931657363)) (node (lf 29140480991253) (lf 963875883977457694) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603545) (lf 698139315229851656) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 8707836055084459556872) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301641) (lf 1134992878205108248) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703145) (lf 123158993895500) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709890961617) (lf 137998641790996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375413) (lf 1044913185855406094) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 936831191234412566) (lf 4630585349)) (node (lf 95119098552453) (lf 1080980469002698776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899512329) (lf 963875885453852724) (lf 4899512329) (lf 4899512329)) (node (lf 13429720636300764741676) (lf 138005219033136) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10537246853) (lf 107214062026798) (lf 90164517273636) (lf 10537246853)) (node (lf 90673421238057828838834188) (lf 963856087936253980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309199059) (lf 963886881375436884) (lf 16309199059) (lf 16309199059)) (node (lf 974935) (lf 675614715459846152) (lf 974935) (lf 974935))) (node (node (lf 7822122132367603810436) (lf 123158390030390) (lf 9002947957855609290808) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 123155906150430) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159866671256) (lf 1044920334828765192) (lf 123159866671256) (lf 123159866671256)) (node (lf 3293453) (lf 1062926485121400844) (lf 3293453) (lf 3293453))) (node (node (lf 84628054252200188107194376) (lf 810740302104395800) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548443) (lf 810742495758942252) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 85222218039318) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 828743699054985236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1543577607) (lf 878296495538143256) (lf 936838887815544864) (lf 1543577607)) (node (lf 100617059377319) (lf 819747501627588636) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302214667) (lf 1135024765921837108) (lf 5302214667) (lf 5302214667)) (node (lf 9298240007368016167116) (lf 138004682096708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671480971) (lf 810742501865848876) (lf 8707800041680603316260) (lf 10671480971)) (node (lf 26941189316623) (lf 92369580572702) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 16912072776) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974953) (lf 1098953083653980168) (lf 974953) (lf 974953))) (node (node (lf 84022336846697872777953286) (lf 10939383880) (lf 1108004263508508740) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 94569274916908) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826971) (lf 137998105083916) (lf 1826971) (lf 1826971)) (node (lf 3473693) (lf 9076861010750892507148) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 783709902878392344) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 131952938647596) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 16844881952) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 6789149498030877360148) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 972878680487821344) (lf 1122313)) (node (lf 92919941079177) (lf 1135001674566696988) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 1008918478931460150) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 1108004263508508699) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 819750800632234030) (lf 9002947947960004640806) (lf 1204243)) (node (lf 1071961176664227982) (lf 864790095105261598) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839151127) (lf 131956429389900) (lf 5839151127) (lf 5839151127)) (node (lf 2072827) (lf 8781478916191355863048) (lf 2072827) (lf 2072827))) (node (node (lf 118209782210711) (lf 131955757965398) (lf 8781713147352444665944) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 123157517500470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 137998239137806) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 6125057700878335901710) (lf 3326245) (lf 3326245))) (node (node (lf 846763051944411276) (lf 864791194214252568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516127) (lf 1008906383766503470) (lf 516127) (lf 516127)) (node (lf 974951) (lf 1130517866685792292) (lf 974951) (lf 974951)) (node (lf 3490133) (lf 1107966880113000468) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 6125057705276382412822) (lf 1335431)) (node (lf 319523) (lf 131951596470296) (lf 319523) (lf 319523)) (node (lf 11953940561512800755716) (lf 1080980470479093806) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1925227) (lf 10402431024) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 1099005860212703264) (lf 13624254603)) (node (lf 15772016811) (lf 963875883843239964) (lf 15772016811) (lf 15772016811)) (node (lf 184723389923400) (lf 16107700296) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852433461) (lf 5534689829625983565832) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525670547) (lf 963869287243235380) (lf 1108004263508508720) (lf 117108525670547)) (node (lf 64324987297813) (lf 918821190503039006) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972287513) (lf 747682759421771784) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 9076861008551869251592) (lf 3178761) (lf 3178761))) (node (node (lf 31338296188949) (lf 6715326495137909162008) (lf 31338296188949) (lf 31338296188949)) (node (lf 7084382990303170461848) (lf 16912810062) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 123709958095056) (lf 1130522263658627092) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506485) (lf 8560262105793049591822) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 8560226081394077073430) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 131956428963864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047159881) (lf 918833285130944564) (lf 7047159881) (lf 7047159881)) (node (lf 132507057873069) (lf 1062950677531951160) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758603405) (lf 12886278307) (lf 1098968476816900132) (lf 13758603405)) (node (lf 103915460010125) (lf 1080980469271134236) (lf 103915460010125) (lf 103915460010125)) (node (lf 16309182611) (lf 123159665180758) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 8707538817509052563464) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309060) (lf 13087801422) (lf 9076861034940148318264) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 1008922875367424030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 1130534357481406472) (lf 778323) (lf 778323)) (node (lf 3293455) (lf 9002749775282748817420) (lf 3293455) (lf 3293455))) (node (node (lf 101715094462601) (lf 123156577845272) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 819749695013699628) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1044916484389994516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 105564056256536) (lf 1098968476816801824) (lf 2617368583)) (node (lf 127005875314855) (lf 123156577878044) (lf 127005875314855) (lf 127005875314855)) (node (lf 42336231399437) (lf 105565330669622) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 138005219033156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 8560262117887677497380) (lf 11745353871)) (node (lf 61026049777679) (lf 131952670916638) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510599237781) (lf 123159664312392) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986815033) (lf 9002749773083725561864) (lf 7986815033) (lf 7986815033))) (node (node (lf 87421443301523) (lf 16107724872) (lf 1108015258624950340) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 123156980629550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1044920335097200652) (lf 2056395) (lf 2056395)) (node (lf 3408159) (lf 9002677718788222386190) (lf 3408159) (lf 3408159))) (node (node (lf 1286299) (lf 1008901984243531800) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 131952938696748) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 138004279394336) (lf 15906709733) (lf 15906709733)) (node (lf 3457357) (lf 1044916484390125588) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143286557491204) (lf 819744752848519196) (lf 1107986671322202144) (lf 9740205143286557491204)) (node (lf 128104447402121) (lf 1080959578549895196) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 123157516763190) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107241) (lf 1130534363923857512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013707411) (lf 107214061240366) (lf 9076861025044543668262) (lf 12013707411)) (node (lf 20401496110) (lf 1080962877219045406) (lf 20401496110) (lf 20401496110)) (node (lf 135804250415315) (lf 131955757334606) (lf 135804250415315) (lf 135804250415315)) (node (lf 1139548161054703804) (lf 1044909887320522760) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7896026205551489900690) (lf 16107962563) (lf 9076861061328427384936) (lf 7896026205551489900690)) (node (lf 1515577) (lf 116561118822484) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 936833944174329870) (lf 16980353181) (lf 16980353181)) (node (lf 3260711) (lf 7969732108252646506510) (lf 3260711) (lf 3260711))) (node (node (lf 8117414155484147122316) (lf 7896026202248525037592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 918839888777412654) (lf 12819292335) (lf 12819292335)) (node (lf 16577798375) (lf 91269867372582) (lf 16577798375) (lf 16577798375)) (node (lf 3424599) (lf 8560262109091584475156) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 9076897043945958047764) (lf 90117)) (node (lf 86441664369572064459407374) (lf 918839887301017624) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 95662746697774) (lf 106115624304824) (lf 106115624304824)) (node (lf 1108016365787996326) (lf 936839992360697894) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 92919001325703) (lf 954852741669879836) (lf 134148203773984) (lf 92919001325703)) (node (lf 828755251310133384) (lf 1080962877084827676) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436465167) (lf 1008923976489680950) (lf 5436465167) (lf 5436465167)) (node (lf 132507124990160) (lf 1099008061853302892) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29138736029715) (lf 123158389964846) (lf 127550328700976) (lf 29138736029715)) (node (lf 12148170899) (lf 7896026205547059920926) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 1135024768069320788) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1720439936224313406) (lf 7969930263337716285448) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 18143619768341) (lf 6346382606463792283672) (lf 18143619768341) (lf 18143619768341)) (node (lf 1405154423445291032) (lf 112161460944968) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778319) (lf 1071941932995690510) (lf 778319) (lf 778319)) (node (lf 3506477) (lf 9076536752677232869390) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3309933) (lf 8560027923010472411158) (lf 1335443)) (node (lf 1351717) (lf 1135019266484568088) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857286) (lf 864791196093300788) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 15906726091) (lf 127553751547952) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997285959254020) (lf 123158389833758) (lf 6789149506826970382372) (lf 9887652997285959254020)) (node (lf 33538393350181) (lf 954848888547246108) (lf 33538393350181) (lf 33538393350181)) (node (lf 16175079633) (lf 131955087114316) (lf 16175079633) (lf 16175079633)) (node (lf 139104664330421) (lf 7969660047360073564168) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516071190661) (lf 105565331415094) (lf 972878680487919672) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 131951999123486) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441764505) (lf 1130504670667014152) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 666609713886167052) (lf 3326217) (lf 3326217))) (node (node (lf 31338296188937) (lf 7822131139562495524888) (lf 31338296188937) (lf 31338296188937)) (node (lf 864792845361676440) (lf 138552827773014) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 843811) (lf 1130538756333289492) (lf 843811) (lf 843811)) (node (lf 3506487) (lf 675621310113693716) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 9076770944255903072278) (lf 11074084997)) (node (lf 1368103) (lf 711654507863588892) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823949) (lf 138002668585028) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 25840603750411) (lf 117659019796566) (lf 936838887815807012) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 138553498763292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 16913400000) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928128694) (lf 828737101985218568) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47830836387863) (lf 15033958563) (lf 1071971067906097220) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 131956429013022) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 698140415009931276) (lf 1810643) (lf 1810643)) (node (lf 3277079) (lf 1071933684510654476) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007061) (lf 774702704026288152) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 918839888643194924) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 1107970730551590934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 6125057704176870785044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 123158389784600) (lf 1107976775717404704) (lf 9597689991)) (node (lf 127005875298439) (lf 864785696924467228) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344827939109294114947140) (lf 131954281726006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927759) (lf 1062963871671484496) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026907785) (lf 123156846370860) (lf 1098969576328527910) (lf 14026907785)) (node (lf 105015105872015) (lf 1008900885134540830) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 16913399880) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597337) (lf 936823494652854280) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171548823) (lf 16107724878) (lf 8781695128555888640080) (lf 118208171548823)) (node (lf 135802102669463) (lf 954862088324022324) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 1107970729880502284) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 747675606019473422) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 7527082313574408159256) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091037) (lf 138553498894380) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 135250333057056) (lf 16443547813) (lf 16443547813)) (node (lf 3539279) (lf 8560117993903508357140) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 82467935748118) (lf 1106053)) (node (lf 999903581552459926) (lf 123158188458008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953551032) (lf 138550142631982) (lf 12953551032) (lf 12953551032)) (node (lf 132506789388457) (lf 1130531060959739942) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11342651529) (lf 131954482839580) (lf 1107999865461932064) (lf 11342651529)) (node (lf 1044936279962452104) (lf 7822239228152575868956) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449862223) (lf 138553498976310) (lf 7449862223) (lf 7449862223)) (node (lf 16577896691) (lf 1108016358136594459) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 819754099167117364) (lf 972891874627551280) (lf 46732801155093)) (node (lf 16308920467) (lf 918839887703670814) (lf 16308920467) (lf 16308920467)) (node (lf 1777753) (lf 16913400032) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 9002947931467330224136) (lf 3293443) (lf 3293443))) (node (node (lf 18143619768329) (lf 7895909108658213191704) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719529) (lf 15033761864) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101321375) (lf 747682760227078164) (lf 15101321375) (lf 15101321375)) (node (lf 3211569) (lf 1071934784022118414) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3342703) (lf 8560117995003019984918) (lf 872488965)) (node (lf 10773348927598900822020) (lf 131951596519448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436416069) (lf 105565196451892) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023324234301610) (lf 138004682096688) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11610988683) (lf 94569275613228) (lf 8560036937906308562980) (lf 11610988683)) (node (lf 59926403915789) (lf 7822338307344378200092) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718215763) (lf 15033958478) (lf 7718215763) (lf 7718215763)) (node (lf 1103514964915290292) (lf 6124994647185017716744) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670533) (lf 963877534855512118) (lf 1107986671322300472) (lf 117108525670533)) (node (lf 134702322573461) (lf 1135019266887221278) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008925627905638552) (lf 1130517864806744072) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3178765) (lf 738667307118886924) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 1134993977716752408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 85222217875478) (lf 1990885) (lf 1990885)) (node (lf 3309881) (lf 738671705165398036) (lf 3309881) (lf 3309881)))) (node (node (node (lf 738671712145571973) (lf 92369916723224) (lf 747687700647411744) (lf 738671712145571973)) (node (lf 10847144907794593103878) (lf 774711505353801756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 1008922876843819060) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057627309) (lf 138004279394372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961448981879698046982) (lf 16913031336) (lf 1098968476817063972) (lf 9961448981879698046982)) (node (lf 1433647) (lf 810740302507048990) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 117653516173384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974965) (lf 1044909887320227848) (lf 974965) (lf 974965))) (node (node (lf 47832446984211) (lf 16913006755) (lf 1062968266563715140) (lf 47832446984211)) (node (lf 65424767508519) (lf 105564660367404) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 85221546786828) (lf 1827027) (lf 1827027)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389))) (node (node (lf 972878684850667668) (lf 1135001674298261528) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 918828887084433452) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 137999849668640) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 7969732111551181389844) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 734173611149213724) (lf 134148203610144) (lf 11208351879)) (node (lf 8486322021408760414342) (lf 7895981168451274506268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114897932) (lf 123157516714038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 1044953871208480856) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13959807116) (lf 138550009159724) (lf 1071947978161815590) (lf 13959807116)) (node (lf 1071961176664260774) (lf 1008901984646184990) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1080980472492359756) (lf 1761367) (lf 1761367)) (node (lf 860217) (lf 828737102790721544) (lf 860217) (lf 860217))) (node (node (lf 118208171532435) (lf 123159530987604) (lf 9076897076931306881104) (lf 118208171532435)) (node (lf 135801968320663) (lf 100066833006646) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 747682759824424974) (lf 16980386013) (lf 16980386013)) (node (lf 3195173) (lf 1044913185855111182) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 1008905282778464280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 864791195690647598) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 90170355908644) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 972858889278619668) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1062931982679539734) (lf 1597573)) (node (lf 158331889238040) (lf 954846689523990552) (lf 158331889238040) (lf 158331889238040)) (node (lf 55531042086981) (lf 131953072914478) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108541542568) (lf 1130537658029604902) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 80396297311661228071944203) (lf 774708756708950046) (lf 1098997064119549984) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 105563585839132) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 116561118134344) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 639585918440816648) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190675) (lf 107214463893556) (lf 1062968266563715120) (lf 99516071190675)) (node (lf 31339638464533) (lf 123158188507166) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 698140414741495816) (lf 5973401673) (lf 5973401673)) (node (lf 3514795) (lf 8781623031379431981064) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 6346391613663047041048) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288703129) (lf 131955086917708) (lf 106115288703129) (lf 106115288703129)) (node (lf 1013431976714764496) (lf 85222083821588) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391797) (lf 1071934784022282254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 972859988790247446) (lf 1409392645)) (node (lf 125905692598437) (lf 1135023664531144728) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973352521) (lf 123158188687412) (lf 5973352521) (lf 5973352521)) (node (lf 1639370194458083372) (lf 101165472186424) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 11610988677) (lf 98967321215011) (lf 936838887815643172) (lf 11610988677)) (node (lf 95119232770189) (lf 131951864954908) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 123159530963028) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 7674521149379438624776) (lf 974903) (lf 974903))) (node (node (lf 7822230220957885309074) (lf 138550680248374) (lf 9076734934150581715000) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 131951999172638) (lf 134702591025301) (lf 134702591025301)) (node (lf 761939) (lf 1130531058946473992) (lf 761939) (lf 761939)) (node (lf 3162383) (lf 1107962482066194444) (lf 3162383) (lf 3162383))) (node (node (lf 84122774184073) (lf 105564391800856) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 7527082324569524437036) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 137998776172566) (lf 1990887) (lf 1990887)) (node (lf 3473723) (lf 81368424120340) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617319431) (lf 783715955561054232) (lf 972867685371379744) (lf 2617319431)) (node (lf 96218610196615) (lf 105564391833628) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758980235) (lf 131956429193268) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167084) (lf 134150821412932) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745222795) (lf 107215270019116) (lf 8781587017975575740452) (lf 11745222795)) (node (lf 61026184060967) (lf 954855490583167006) (lf 61026184060967) (lf 61026184060967)) (node (lf 134704738771155) (lf 123159530078280) (lf 134704738771155) (lf 134704738771155)) (node (lf 974937) (lf 1107960283042938888) (lf 974937) (lf 974937))) (node (node (lf 84023517438318590189256710) (lf 13086867528) (lf 1071984262045827140) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 123156846411820) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 936833944040112140) (lf 1728715) (lf 1728715)) (node (lf 3490077) (lf 9076870017950147264524) (lf 3490077) (lf 3490077))) (node (node (lf 237595) (lf 7527055291976643887128) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 138550008414252) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 114359611818016) (lf 7852564549) (lf 7852564549)) (node (lf 3375437) (lf 9002758786880050085908) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1188963496369373188) (lf 783715955829489692) (lf 1044936275599491104) (lf 1188963496369373188)) (node (lf 128104447402149) (lf 783712101901647900) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970472298815690) (lf 1080976072969388086) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 131957436268718) (lf 1062977065811017832) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1543675923) (lf 105564794544174) (lf 8560262118987189125158) (lf 1543675923)) (node (lf 167129056133164) (lf 810734799177547806) (lf 167129056133164) (lf 167129056133164)) (node (lf 65426781003799) (lf 138554572898380) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056435) (lf 9076626821371245559816) (lf 2056435) (lf 2056435))) (node (node (lf 118209782145159) (lf 138552827732054) (lf 9076861052532334362712) (lf 118209782145159)) (node (lf 9076626847213796245654) (lf 131953610522678) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1130504671069667342) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 6789140487533087719438) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 819738699897421848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1080963977804431406) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1044925283906158628) (lf 7986798631) (lf 7986798631)) (node (lf 3539285) (lf 8560226080294565445652) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 738672805482364950) (lf 1597575)) (node (lf 1351843) (lf 138548666236952) (lf 1351843) (lf 1351843)) (node (lf 11953940565910847266820) (lf 1080981569990737966) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449976939) (lf 16844881968) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 819744752982736926) (lf 1108013059601661984) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 123158188490780) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184723389907016) (lf 16913006664) (lf 184723389907016) (lf 184723389907016)) (node (lf 139104664576213) (lf 666607513789169672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283283) (lf 123157383241780) (lf 1099005860212703280) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 86866653675550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973385241) (lf 1130494775062216712) (lf 5973385241) (lf 5973385241)) (node (lf 3211529) (lf 9076870015751124008968) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 864778000074522648) (lf 48930482233365) (lf 48930482233365)) (node (lf 864792845495992488) (lf 123159530766420) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709958062288) (lf 1044920335634071572) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522869) (lf 8781623034677966864398) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 9002947939163911618582) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 138553498730520) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5973286921) (lf 954862082686779444) (lf 5973286921) (lf 5973286921)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758734477) (lf 13087801512) (lf 828752495953510436) (lf 13758734477)) (node (lf 130304812884133) (lf 1135023664799580188) (lf 130304812884133) (lf 130304812884133)) (node (lf 8929188018558074372242) (lf 131955758202966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805995245751) (lf 8781325793804024987656) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237015) (lf 116561320345684) (lf 9076870042139403075640) (lf 1237015)) (node (lf 9002857885867424759972) (lf 1080980469405351966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 1130537656016338952) (lf 778267) (lf 778267)) (node (lf 3326223) (lf 972854491231944716) (lf 3326223) (lf 3326223))) (node (node (lf 119307280507017) (lf 138549740634136) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 7527091331768779194412) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1062930883167911956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 107215269855256) (lf 1107975676205760544) (lf 122887)) (node (lf 127004935774343) (lf 131952670900252) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928820162629) (lf 918839889314283574) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 972891879123910736) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 8781623046772594769956) (lf 783713206178758790)) (node (lf 91277957943850287122169870) (lf 138549740683294) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771093) (lf 131955757334600) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986683961) (lf 747672309497905160) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615582834835) (lf 16913031240) (lf 1108016358136594500) (lf 100615582834835)) (node (lf 101717107957927) (lf 131953073651758) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 1130531059214909452) (lf 1663131) (lf 1663131)) (node (lf 3440927) (lf 6051207674188580175886) (lf 3440927) (lf 3440927))) (node (node (lf 1302683) (lf 1080959578281459736) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 138550008463404) (lf 12685058205) (lf 12685058205)) (node (lf 16443580645) (lf 129752774836256) (lf 16443580645) (lf 16443580645)) (node (lf 3539277) (lf 1062930883168043028) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1188989885655097350) (lf 105564056289308) (lf 114354578554912) (lf 1188989885655097350)) (node (lf 101716168319113) (lf 864790094971043868) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472097464460) (lf 131953609785398) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107217) (lf 1130537662458789992) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161191059) (lf 918829992434565166) (lf 972878680487821360) (lf 14161191059)) (node (lf 20401496108) (lf 1135006072747491358) (lf 20401496108) (lf 20401496108)) (node (lf 119311441748119) (lf 138552827101262) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054572732) (lf 1062924286098440200) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7896026202252887867526) (lf 16913268899) (lf 9076870070726705397868) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 117660630450262) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826911) (lf 1130522263255973902) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 8560027918612425900046) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1008906382290108440) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 105564793847854) (lf 12819292319) (lf 12819292319)) (node (lf 15638257831) (lf 137999849750566) (lf 15638257831) (lf 15638257831)) (node (lf 3490135) (lf 9003056024455457079316) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 738672804677025814) (lf 90119)) (node (lf 105014031999119) (lf 105563317452824) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304824) (lf 963865983540854830) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841))) (node (node (lf 10268778629) (lf 963859940924637212) (lf 135247849619488) (lf 10268778629)) (node (lf 1044936279962468516) (lf 1135006072613273628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028331806735) (lf 1080981570527608886) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507124957392) (lf 1108015258624950299) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46731190509587) (lf 131953073610798) (lf 130849266237488) (lf 46731190509587)) (node (lf 16308936883) (lf 1008906382692761630) (lf 16308936883) (lf 16308936883)) (node (lf 1108004270019068054) (lf 138553499222100) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162371) (lf 8560226073697495678984) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 864776900562878488) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 11274928200) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 7969741115451901263886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3244399) (lf 9076536757075279380502) (lf 1597587)) (node (lf 29140078338053) (lf 954846689524039704) (lf 29140078338053) (lf 29140078338053)) (node (lf 1468229558850879494) (lf 7896026217641687826484) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 15906726059) (lf 138004279394352) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474035109892) (lf 131952335372318) (lf 747687702660694052) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 123155771883548) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430988) (lf 138552156880972) (lf 131956429430988) (lf 131956429430988)) (node (lf 1135041812513980628) (lf 9002677715489687502856) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 107214598111286) (lf 1044936275599589432) (lf 117108257235077)) (node (lf 101716973740197) (lf 138549068890142) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509721) (lf 85221278515208) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391755) (lf 666609715228344332) (lf 3391755) (lf 3391755))) (node (node (lf 48930482233353) (lf 7895918115857467949080) (lf 48930482233353) (lf 48930482233353)) (node (lf 516147) (lf 16107962536) (lf 516147) (lf 516147)) (node (lf 13060808272824844976162) (lf 85222217744406) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3178809) (lf 6789077440436839301140) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 9076861016248450646038) (lf 10000375941)) (node (lf 30239724199943) (lf 711654508266242076) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 1008918478797242420) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823917) (lf 118757658394692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43432789794827) (lf 15033761955) (lf 972867685371641892) (lf 43432789794827)) (node (lf 1062944631225090188) (lf 138554572505116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 954875276826345544) (lf 48933972254741) (lf 48933972254741)) (node (lf 1112522164304265398) (lf 74771354353672) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447000599) (lf 15033983168) (lf 1098992666072973380) (lf 47832447000599)) (node (lf 1499191) (lf 138553498779678) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 85221546655756) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 1107962482066489356) (lf 3375385) (lf 3375385))) (node (node (lf 119309428007049) (lf 7895981166252251250712) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 123158188621868) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130538756467507222) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 738671705970737172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 131952335323160) (lf 4563796000) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 7527046286976412385308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344237589254090412032012) (lf 138551351492662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449731119) (lf 1071971070926241872) (lf 7449731119) (lf 7449731119))) (node (node (lf 9530605704) (lf 123158389948460) (lf 936839987327434790) (lf 9530605704)) (node (lf 131404458746023) (lf 783713201413275678) (lf 131404458746023) (lf 131404458746023)) (node (lf 1098997070630109332) (lf 131955086180428) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852597305) (lf 972852292208689160) (lf 7852597305) (lf 7852597305))) (node (node (lf 100615582834823) (lf 16912769102) (lf 9003056057440805912656) (lf 100615582834823)) (node (lf 100617327796375) (lf 123157383282740) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 698140415144149006) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 78068547059726) (lf 3211553) (lf 3211553))) (node (node (lf 85835946946058649289785356) (lf 810731501045317656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564735) (lf 138554572636204) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 138005219033120) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8781478922788425629716) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 936831191234117654) (lf 1138821)) (node (lf 999903581552459918) (lf 131954281480216) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 1008918478394589230) (lf 1663171) (lf 1663171)) (node (lf 131957033582820) (lf 1062940781927301158) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 756688309476966532) (lf 138549405122588) (lf 1044953867785797664) (lf 756688309476966532)) (node (lf 1400875) (lf 7896026204447548293148) (lf 1400875) (lf 1400875)) (node (lf 6375989263) (lf 138554572718134) (lf 6375989263) (lf 6375989263)) (node (lf 16443662547) (lf 1108016360619688046) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 105565197197364) (lf 1098992666072973360) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 105563720106014) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603593) (lf 698134917183275016) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 9076734907762302648328) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188951) (lf 1008892088638734360) (lf 31338296188951) (lf 31338296188951)) (node (lf 106115288719513) (lf 16107503688) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967038111) (lf 1130494775867523092) (lf 14967038111) (lf 14967038111)) (node (lf 3244337) (lf 828740401325604878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 8781478923887937257494) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 138548666286104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286981) (lf 105565196501044) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 138005084799024) (lf 1941613) (lf 1941613))) (node (node (lf 13758472331) (lf 107213927809068) (lf 9076545771971115532324) (lf 13758472331)) (node (lf 90671650296583557193433100) (lf 1080976071224557596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5704933395) (lf 16107700302) (lf 5704933395) (lf 5704933395)) (node (lf 1135041811574325428) (lf 675614714117668872) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136348821) (lf 123157516566563) (lf 7969930289725995352120) (lf 117110136348821)) (node (lf 103916265447589) (lf 954849988058923038) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374647448) (lf 972862740790706184) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195149) (lf 76969035431948) (lf 3195149) (lf 3195149))) (node (node (lf 84628054252196339615170568) (lf 774711505085366296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1548467) (lf 783720898397323308) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 137998776008726) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 747678904554356756) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 107213659242520) (lf 90163174998048) (lf 1105927)) (node (lf 10847144912192639614982) (lf 783718704608559132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1135023666410192948) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 129752774836292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 783720904101576748) (lf 7969930278730879074340) (lf 9961593105863866925062)) (node (lf 26941189349415) (lf 105564391850014) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 15033024584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913385) (lf 1062924286098145288) (lf 7986913385) (lf 7986913385))) (node (node (lf 30238650327047) (lf 16913031360) (lf 1071975465952673860) (lf 30238650327047)) (node (lf 65424767508503) (lf 94569274867756) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 828747552983023628) (lf 1827019) (lf 1827019)) (node (lf 3391773) (lf 9076842996352382992396) (lf 3391773) (lf 3391773))) (node (node (lf 972878684850667656) (lf 6715398552731947221016) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 954857684640268332) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 10402267168) (lf 7047258149) (lf 7047258149)) (node (lf 3260743) (lf 8707601874500905631764) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208417415) (lf 107213659275292) (lf 135247849455648) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008900885000323100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 131953609736246) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1130531064315183192) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13959807112) (lf 138551552737324) (lf 1107976775717650470) (lf 13959807112)) (node (lf 1071952929991475342) (lf 1080959578684112926) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7986683991) (lf 1080981572004003916) (lf 7986683991) (lf 7986683991)) (node (lf 729145) (lf 7674674271766769500168) (lf 729145) (lf 729145))) (node (node (lf 100615985488007) (lf 138552693514324) (lf 8707908156658962727000) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 100066833055798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 1130494775464869902) (lf 15101304989) (lf 15101304989)) (node (lf 3227941) (lf 1071934784021987342) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 1080962876816392216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 819750794927980590) (lf 4228243487) (lf 4228243487)) (node (lf 909415) (lf 936838887815544859) (lf 909415) (lf 909415)) (node (lf 3391829) (lf 1044916484390289428) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1071939182068498454) (lf 1138823)) (node (lf 158331889221656) (lf 963853888912949272) (lf 158331889221656) (lf 158331889221656)) (node (lf 46734412128261) (lf 138550142681134) (lf 46734412128261) (lf 46734412128261)) (node (lf 131957033582760) (lf 1130538757541249062) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 878296495940796446) (lf 1108004263508508704) (lf 9597722763)) (node (lf 15772000427) (lf 105563585888284) (lf 15772000427) (lf 15772000427)) (node (lf 44535523156041) (lf 117660629778504) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 7969633025762309292040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 918833290969448500) (lf 1071975465952673840) (lf 117108257235091)) (node (lf 64325255864357) (lf 131954281529374) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401625) (lf 85221278220296) (lf 5973401625) (lf 5973401625)) (node (lf 3547567) (lf 8781695088973470040072) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 6420178589958019465240) (lf 48932092846103) (lf 48932092846103)) (node (lf 101716973658265) (lf 15033761870) (lf 101716973658265) (lf 101716973658265)) (node (lf 1013431976714764496) (lf 137998641954836) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424565) (lf 1098956382189158414) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1044917583901917206) (lf 2483134469)) (node (lf 99517145063557) (lf 1080981568514342936) (lf 99517145063557) (lf 99517145063557)) (node (lf 7047094345) (lf 131954281709620) (lf 7047094345) (lf 7047094345)) (node (lf 139104396091627) (lf 138001057873976) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472325) (lf 98967322124340) (lf 972867685371478052) (lf 13758472325)) (node (lf 130303739125925) (lf 138548934721564) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 131955623985236) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 7969669054559328321544) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230218758660702340) (lf 13087801416) (lf 8560262128882793775160) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 138549068939294) (lf 134702859460757) (lf 134702859460757)) (node (lf 761931) (lf 1062934733338279944) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 7674584201973245181964) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462613) (lf 92369177870360) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 7822230229749414133804) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 936833944711200790) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 936830091722489876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 810737553325326360) (lf 1044925280483049504) (lf 73735)) (node (lf 127005338443943) (lf 92369446305820) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053954476615417994) (lf 138553498959924) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 138005084799044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 94568939323436) (lf 9002947946860493013028) (lf 10671480967)) (node (lf 61026184060943) (lf 963862689837924382) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530389) (lf 131955623100488) (lf 119311307530389) (lf 119311307530389)) (node (lf 974905) (lf 7674584199774221926408) (lf 974905) (lf 974905))) (node (node (lf 84023517546404981246148614) (lf 117660831105096) (lf 1099005860212703300) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 95668786495534) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056403) (lf 972862741059141644) (lf 2056403) (lf 2056403)) (node (lf 3522845) (lf 666610812324053006) (lf 3522845) (lf 3522845))) (node (node (lf 253979) (lf 783709903281045528) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 918828887218683948) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 118757658394656) (lf 7852564517) (lf 7852564517)) (node (lf 3391821) (lf 828743699055116308) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205143286557491204) (lf 878297595318222876) (lf 1071957873766367264) (lf 9740205143286557491204)) (node (lf 101716168335497) (lf 783712102304301084) (lf 101716168335497) (lf 101716168335497)) (node (lf 990906280989769868) (lf 1135019268497834038) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131957436235950) (lf 1130533264412213352) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 82814444134824463330082835) (lf 107215270035502) (lf 8707836071577133973542) (lf 82814444134824463330082835)) (node (lf 167129056133164) (lf 7822230222052832739358) (lf 167129056133164) (lf 167129056133164)) (node (lf 7986667543) (lf 131955623100494) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 936823494653018120) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 138552827994198) (lf 9076870059731589120088) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 12886278216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 85221681168398) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 738668408778031118) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873428) (lf 7527091320773662916632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 1135007173332877358) (lf 12953575599) (lf 12953575599)) (node (lf 843815) (lf 1062939682415673380) (lf 843815) (lf 843815)) (node (lf 3359063) (lf 9002947938064399990804) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 738672806824542230) (lf 1204363)) (node (lf 1368227) (lf 918817892102406168) (lf 1368227) (lf 1368227)) (node (lf 11953940565911115702276) (lf 131956429144110) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315742795) (lf 114359611818032) (lf 7315742795) (lf 7315742795))) (node (node (lf 7453250302387237781643) (lf 105564056305694) (lf 1108015258624950304) (lf 7453250302387237781643)) (node (lf 1417261) (lf 131954281512988) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 112163071574092) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104664576181) (lf 6789068426640514777096) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86321931657349) (lf 123158390014004) (lf 1099008059235991600) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 954849988058873886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973286937) (lf 85221278351368) (lf 5973286937) (lf 5973286937)) (node (lf 3227913) (lf 7969633027961332547596) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 711652308840333336) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 131955623788628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709823844560) (lf 1130531059751780372) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359031) (lf 8781713106670514438158) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 9076734915458884042774) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 138554572472344) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028745) (lf 123157382496308) (lf 7047028745) (lf 7047028745)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479093893) (lf 11275624520) (lf 7674674287159932289060) (lf 112710479093893)) (node (lf 130303739076749) (lf 1080981568782778396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 138552827969622) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 9076473698983914684424) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 17044108140563) (lf 117660630409302) (lf 972891874627551300) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 1135023664933797918) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 680011) (lf 1130538755527983112) (lf 680011) (lf 680011)) (node (lf 3522835) (lf 1098955282677366796) (lf 3522835) (lf 3522835))) (node (node (lf 119309428007063) (lf 864785696656031768) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 7896026213243641315372) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 1071938082556870676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 89620398800920) (lf 91262686642208) (lf 2617434119)) (node (lf 100617059360903) (lf 138549740666908) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388872717) (lf 954868686333313078) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130522267685158992) (lf 1957999) (lf 1957999))) (node (node (lf 9597722761) (lf 94568939372588) (lf 9076770951952484466724) (lf 9597722761)) (node (lf 91277957943849737030778894) (lf 6641602572536254922782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206549) (lf 138552827101256) (lf 134705007206549) (lf 134705007206549)) (node (lf 958569) (lf 7674593206973476683784) (lf 958569) (lf 958569))) (node (node (lf 118207768879251) (lf 112161125417036) (lf 8560262142076933308496) (lf 118207768879251)) (node (lf 105015777091751) (lf 138550143418414) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956932425629850) (lf 1062934733606715404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473695) (lf 8781325797102559870990) (lf 3473695) (lf 3473695))) (node (node (lf 1269907) (lf 1135002773809905688) (lf 1269907) (lf 1269907)) (node (lf 16980091061) (lf 1008922876306948140) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 130852286480416) (lf 15638241445) (lf 15638241445)) (node (lf 3359055) (lf 1098959680723877908) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989885655097348) (lf 107215269888028) (lf 118753161936928) (lf 1188989885655097348)) (node (lf 128105521160357) (lf 810733699665920028) (lf 128105521160357) (lf 128105521160357)) (node (lf 1062970472298815628) (lf 138550679552054) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507192074449) (lf 1108013062084804712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14161207443) (lf 918841538044854318) (lf 1107986671322202160) (lf 14161207443)) (node (lf 1466419) (lf 819741998432305182) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 16913268814) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548160517701820) (lf 1071931485487398920) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026205551489900678) (lf 16913268931) (lf 9076897092324469669996) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 15033958568) (lf 3825655861) (lf 3825655861)) (node (lf 6376054863) (lf 1044920335231418382) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 8707601871202370748430) (lf 3326247) (lf 3326247))) (node (node (lf 18144022421519) (lf 1080963976328036376) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 123158188638254) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527)) (node (lf 3539287) (lf 9076843000750429503508) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 82466593570838) (lf 155659)) (node (lf 855771350710796430) (lf 954868684320047128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567420) (lf 123156979843118) (lf 12953567420) (lf 12953567420)) (node (lf 1621353597059760200) (lf 1130522264866586662) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11342520453) (lf 123158389817372) (lf 1044949469739221024) (lf 11342520453)) (node (lf 1044928033423917192) (lf 864791194482688028) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7449731147) (lf 1135024766056054838) (lf 7449731147) (lf 7449731147)) (node (lf 132506990739664) (lf 1108015261108060268) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 29139004497941) (lf 138550143377454) (lf 134148203774000) (lf 29139004497941)) (node (lf 12282388627) (lf 1080963976730689566) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101206) (lf 138554572963924) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3195139) (lf 8707800026287440527368) (lf 3195139) (lf 3195139))) (node (node (lf 31337759301653) (lf 702645109585575960) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974313) (lf 116559507521608) (lf 101717107974313) (lf 101717107974313)) (node (lf 778271) (lf 1130538755930636302) (lf 778271) (lf 778271)) (node (lf 3506479) (lf 8781397854696597929998) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 9076545764274534137878) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 963853888912998424) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387750406) (lf 1008906384169156660) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 16040943819) (lf 129752774836272) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 131954482855966) (lf 7674593222366639472676) (lf 9887797121270128132100)) (node (lf 59926672416805) (lf 131951864905756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 116561118134350) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 675614713043927048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136316053) (lf 100066497511478) (lf 1071957873766465592) (lf 117110136316053)) (node (lf 134702591025331) (lf 1008918477320847390) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622493337) (lf 137997836648456) (lf 123709622493337) (lf 123709622493337)) (node (lf 3457291) (lf 8707529812508821061644) (lf 3457291) (lf 3457291))) (node (node (lf 48932092911641) (lf 1008893188150378520) (lf 48932092911641) (lf 48932092911641)) (node (lf 417835) (lf 16913268904) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 747682760361295894) (lf 1892581) (lf 1892581)) (node (lf 3211577) (lf 7969669061156398088212) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11074117765) (lf 878287699444989976) (lf 9076870023447705403414) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 1008893188418813980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 131953475567668) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091597) (lf 138003205521476) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 43433863536651) (lf 15033983144) (lf 1044925280483311652) (lf 43433863536651)) (node (lf 1062952877763674252) (lf 774711505488019486) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132995510293) (lf 131955086164040) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805122822326) (lf 936823494652723208) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 30238650327059) (lf 16107700387) (lf 1107999865461932100) (lf 30238650327059)) (node (lf 31339772796967) (lf 138554572521502) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056413) (lf 738675560435449868) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 9002947933666353479692) (lf 3408153) (lf 3408153))) (node (node (lf 828746454143238280) (lf 1008900884731887640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 131954281644076) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315726437) (lf 90170355646496) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 6789140490831622602772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 131954482806808) (lf 129749620228128) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 774704903049543708) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827885064449117683724) (lf 100060793208886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503516619794991923246) (lf 1130534362313244752) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358739894408) (lf 131952939393068) (lf 972868784883269670) (lf 114358739894408)) (node (lf 131403384938639) (lf 783713201815928862) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 138552155947084) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852466233) (lf 1098953083654111240) (lf 7852466233) (lf 7852466233))) (node (node (lf 118209782161559) (lf 16913031246) (lf 9076843033735778336848) (lf 118209782161559)) (node (lf 135801968418983) (lf 138550546071604) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305045) (lf 85221680873486) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 78069889237006) (lf 3244321) (lf 3244321))) (node (node (lf 85837127537679366701088780) (lf 7822230218754297856024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309039) (lf 1008905284254859310) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 747687708499165220) (lf 7449944167) (lf 7449944167)) (node (lf 3211601) (lf 9076626827968315326484) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 972859988789952534) (lf 1204357)) (node (lf 8191210140077751713934) (lf 138551351246872) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 1080976072432517166) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 1071947981182058534) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1138699) (lf 92369916772382) (lf 1062968266563715104) (lf 1138699)) (node (lf 3154485291) (lf 1008906382558543900) (lf 3154485291) (lf 3154485291)) (node (lf 7449731087) (lf 112163071557704) (lf 7449731087) (lf 7449731087)) (node (lf 16443662515) (lf 1130538762373087342) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 107215270084660) (lf 1107999865461932080) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 954868684722700318) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 698136016694919176) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 8560262102494514708488) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 1080949682676662296) (lf 48930482233367) (lf 48930482233367)) (node (lf 101717107875993) (lf 16912810056) (lf 101717107875993) (lf 101717107875993)) (node (lf 123710025179345) (lf 85222083657748) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 972855590743736334) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 9076626829067826954262) (lf 2483101701)) (node (lf 99517413531813) (lf 1008922874964770840) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 954868686199095348) (lf 7047028805) (lf 7047028805)) (node (lf 1639370194860933164) (lf 135247849455643) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 112710479093899) (lf 95668787241006) (lf 828752495148138532) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 954848888547295260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430150867) (lf 16913006670) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 6789077433839769534472) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 123157517459510) (lf 8560226100085774745656) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 963857187447881758) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687640) (lf 1130522262853320712) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244301) (lf 972854491231813644) (lf 3244301) (lf 3244301))) (node (node (lf 84628054252200188107210760) (lf 783718704340123672) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548459) (lf 1008901985585709100) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 1130504671606538262) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 81367081943060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006706695) (lf 774708756306296856) (lf 90164517175328) (lf 1006706695)) (node (lf 88859811120685952352403462) (lf 810740302372831260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 1080981570393391156) (lf 5302231115) (lf 5302231115)) (node (lf 139104127393965) (lf 130852286480452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593105864873598982) (lf 878297596391964716) (lf 8560226089090658467876) (lf 9961593105864873598982)) (node (lf 34637904994343) (lf 92369580523550) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974708232082422267924) (lf 16106766408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913337) (lf 1071931485487104008) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447049751) (lf 112163272884296) (lf 1098997064119550020) (lf 47832447049751)) (node (lf 30239992635415) (lf 918828893258481708) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056415) (lf 85221546950668) (lf 2056415) (lf 2056415)) (node (lf 3440925) (lf 9003074034455920082956) (lf 3440925) (lf 3440925))) (node (node (lf 972878684850651272) (lf 864786796167675928) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 123156845625388) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 10402431008) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 9002749779680795328532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 747680011046158471) (lf 774708756574732316) (lf 101159633616928) (lf 747680011046158471)) (node (lf 101716168335525) (lf 1080958479038251036) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 138550679502902) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 1130537661385048152) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13959790728) (lf 810743601377476654) (lf 7969930279830390702118) (lf 13959790728)) (node (lf 1071961176664260750) (lf 6715425577628246376478) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401623) (lf 1135024767532449868) (lf 5973401623) (lf 5973401623)) (node (lf 7047159865) (lf 7969822176946659196936) (lf 7047159865) (lf 7047159865))) (node (node (lf 118208171532423) (lf 123159665205334) (lf 8781695132953935151192) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 963870387090407478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 85221681004558) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 1107963581577822222) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 1135006072344838168) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 7896026214343152943150) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 936838892849070116) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 1098959680724041748) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1107967979624333334) (lf 1204359)) (node (lf 303139) (lf 123155503448088) (lf 303139) (lf 303139)) (node (lf 11953868503918762827780) (lf 1008922876441165870) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 131957033566376) (lf 138001057775664) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 11476770955) (lf 783715955963707422) (lf 1071984262045827104) (lf 11476770955)) (node (lf 11745452171) (lf 954868684588482588) (lf 11745452171) (lf 11745452171)) (node (lf 1513254010252525640) (lf 15033958472) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2007157) (lf 8559928836122088685576) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 98966985883700) (lf 1098997064119550000) (lf 99516339626131)) (node (lf 64325255864341) (lf 138551351296030) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385289) (lf 738675560167014408) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 9076842994153359736840) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 6641539518842936737816) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288604825) (lf 16107503694) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709958095064) (lf 936833944576983060) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473717) (lf 1107963581578117134) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 1107967979624628246) (lf 4630618117)) (node (lf 99517413499013) (lf 1135024764042788888) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416009) (lf 138551351476276) (lf 5436416009) (lf 5436416009)) (node (lf 132507057873101) (lf 1130531062167699512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11611119757) (lf 100066833752118) (lf 1044925280483147812) (lf 11611119757)) (node (lf 130303739125901) (lf 1008922875233206300) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 138552693751892) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 8559964864919107715080) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7822230220957683957892) (lf 112163273834572) (lf 9076770962947600744504) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 7896161313535881281566) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1071941932593037320) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 8707601870102859120652) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507029) (lf 92369177919512) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 1008905284120641580) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 972858889278324756) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1543626759) (lf 819744752580083736) (lf 1062939679260966944) (lf 1543626759)) (node (lf 100616656707719) (lf 954855490448949276) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 138554572701748) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 135250333057092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222791) (lf 107213927022636) (lf 9076734923155465437220) (lf 11745222791)) (node (lf 61026049810447) (lf 123156577894430) (lf 61026049810447) (lf 61026049810447)) (node (lf 134705007239381) (lf 138552692867144) (lf 134705007239381) (lf 134705007239381)) (node (lf 7986815065) (lf 7969732104954111623176) (lf 7986815065) (lf 7986815065))) (node (node (lf 84023517546408279781031942) (lf 15033983048) (lf 1108013059601662020) (lf 84023517546408279781031942)) (node (lf 93696104730989123407855654) (lf 95668786544686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728667) (lf 1130522263121756172) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 6051198666989325418510) (lf 3359007) (lf 3359007))) (node (node (lf 221203) (lf 7895990173451506008088) (lf 221203) (lf 221203)) (node (lf 16980123837) (lf 1135019267826745388) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 127553751547936) (lf 6778560549) (lf 6778560549)) (node (lf 3440973) (lf 936830091722620948) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1188989884648439812) (lf 810737553593761820) (lf 1098979471933243424) (lf 1188989884648439812)) (node (lf 128105521160359) (lf 1008901984511967260) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062963875027697804) (lf 963870381587415094) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407344877742) (lf 1071984265065775208) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 95668450951214) (lf 8781623047872106397734) (lf 10134659219)) (node (lf 167129056133164) (lf 1008905283181117470) (lf 167129056133164) (lf 167129056133164)) (node (lf 103367511432038939215151126) (lf 138552692867150) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139548161054703836) (lf 972852292208853000) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7895918115861830975622) (lf 16107962531) (lf 9076897081329353392216) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 112163072311372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 137998239301646) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7674584203072756809742) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873420) (lf 819738700300075032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 105564793798702) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 1071946881670430756) (lf 16040927463) (lf 16040927463)) (node (lf 3408215) (lf 9076734914359372414996) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335435) (lf 3195245) (lf 7674584207470803320854) (lf 1335435)) (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 5839118409) (lf 138553498910766) (lf 5839118409) (lf 5839118409)) (node (lf 7315742763) (lf 138002668585008) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 107215269904414) (lf 1108016358136594464) (lf 1155085)) (node (lf 26941055131685) (lf 138551351279644) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206733) (lf 963882483328925772) (lf 15101206733) (lf 15101206733)) (node (lf 139104664461525) (lf 666607516205088776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516339658901) (lf 131953476263988) (lf 1108015258624950320) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 963857187447832606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691760790363645214744) (lf 137997836484616) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260681) (lf 666609712812425228) (lf 3260681) (lf 3260681))) (node (node (lf 48929945329673) (lf 7526983234382605828120) (lf 48929945329673) (lf 48929945329673)) (node (lf 833265998702641304) (lf 138552693555284) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 843877) (lf 1062934734143586324) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 9076861011850404134926) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 8560262110191096102934) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 6346391615862070296604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 131953475518516) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900154029) (lf 1130538758749208632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046286980775231620) (lf 13087604808) (lf 7969822192339821985828) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 1135024764311224348) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158341) (lf 16107962560) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805928259798) (lf 738665108095631368) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 17044108140551) (lf 117660831973462) (lf 1044949469739221060) (lf 17044108140551)) (node (lf 9002839869819446395028) (lf 1080981568916996126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 698136016963354636) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195157) (lf 972854491232108556) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 774702703623634968) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 1008906383632285740) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 1098959680723746836) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 89620398850072) (lf 972868784883023904) (lf 188423)) (node (lf 127005875364007) (lf 6420241642551826022428) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162573) (lf 963875885588070454) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960527) (lf 1044949473161969744) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026924173) (lf 107213927071788) (lf 9076861023945032040484) (lf 14026924173)) (node (lf 96218744414351) (lf 774706002158518302) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854716114) (lf 16107962440) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 958553) (lf 7969741112153366380552) (lf 958553) (lf 958553))) (node (node (lf 87421443301511) (lf 15033983054) (lf 8707836094666878156880) (lf 87421443301511)) (node (lf 101717107859607) (lf 105565197238324) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 9076473702282449567758) (lf 3490079) (lf 3490079))) (node (node (lf 1269899) (lf 864790094702608408) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 1080981569856520236) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 138004682096672) (lf 16443613413) (lf 16443613413)) (node (lf 3408207) (lf 7674674278363839266836) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10268778631) (lf 89620667236380) (lf 127550328700960) (lf 10268778631)) (node (lf 128104447385737) (lf 7527082315773431414812) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 1008922876978036790) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 1130538761970434152) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7748434236364146507923) (lf 95668451000366) (lf 114354578554928) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 819741998834958366) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 16913399886) (lf 135804250415255) (lf 135804250415255)) (node (lf 9335178535360133824700) (lf 1098953083654275080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551422750854) (lf 16913400003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 16107700392) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1130531059349127182) (lf 778327) (lf 778327)) (node (lf 3375405) (lf 8781388847497343172622) (lf 3375405) (lf 3375405))) (node (node (lf 86441664369572614550798358) (lf 1135007171856482328) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 864796144030826654) (lf 131954281660462) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911015) (lf 91269867536422) (lf 16040911015) (lf 16040911015)) (node (lf 3277145) (lf 9076861015148939018260) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p33124 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42f40de861d0c32429c30fc5fb24051876390880d0f1e1dec39187b90fa21c6c41a8707102237b42fc92c309fe429c362817b043217d4924868901e21694213824b2166002430d861d0c3e15f416884910fbe03bc41b809f0e4a024a967d2cf21ae17c491392c5214d4b3e2fc84ff0d8a4b3634592cb8dc24352964c4bd0836430a963c151001207ec04780c501b63dda962c5fb043a09b2961c5fb043a0dac136c26d0d6f0b2c17c90b28c33435c2fa82190e361c8c39088350f72203440887d10ef6109c126824b0d6e0b2c2d286190c36434c2fb8676a58301dc94ec0312185490e10c81910692490c03d529b80aa433437690bd2536429c10e85fb04ee480c135901f06c2064c86b807b24564ad294dd0cd253a17e402a929b00f61c8c39087b9101a1f443bd92bb0d164afe36f90d4a57b0b4412552bb843217d41268427068a13ac36252b98596036a94ed0cd00aa435c95a87c710661c6494e52b78f9e4a9c12552b58be213b421352b38f8e0644419871900f14ac68e887c8a55f1b7486a52ad8016005c955c4db066604d2939c219031a0d240a8927304994aa636890d6a54f20343bd52a5830207140df90cd1f9213bc0798152a547153423952a18bfa1b2427ec5b90ced13ee27e84fb0ab94a7e9108814a53b01ec94dc1a520a14a66169824a8a0f16e435245058a0a152c2835297898a106a1a1c05f085e13d4947834302a94a560c69050a527062c828529186a649da0a9c42702a60d0e1a187cca51f17c427a8426a51b206c945c07925132034390528783760dd6032808c86e70dcc1da8374a50b176c3095277843249da941c2cb0ce54a0610c82d10496032c93fc77724fb20bc39b527b801e002c0ba5279801605da93bc5eb00ba093293ac21901e6061c1a4824d02aa49ce3bc8343904e1d0a19fc343075a0cfa938c56720e316242ca4ed182fa3ec40cf907082fb06740d48fb682f305f400b81788d5b3a6c76883191d7d1aa607b812e8cb71ab42d586a8815f007405791988caf196c2d486568f0320b43c0526f8d3232da936c3b1075608362c5820ca4d70fec1fe826ca4d30fe41b652678b82009a932c0f702ed19be2d4866ea4c71ee440e4229842e00d41558228a4c303dc09a525f825a0cf2363d1bf0d551b0e36185b30d8d49761fb8406a35b076c8d6855ca4b3046492c4845843a1804136459d875e0edc203459b8b3a15042cd47b7908a0ea43dd87b6a4b720fc3d0c8310f4149662b9917ea4af1b0435f836b0a0507de0ec81f6a4ab12c434a5253843e0a4c013522f80aa48ba928d185072e04ba927c34b049949361fa8400a49700642e152498bea109291dc02f2475491e0308426a48b08742ff85c2a4870934920c6750e3148fe07e84fb097548f621b9228a477085c21b8053045248e603b876b8ed648de41a871a8f1b20bc3c652358c0e092c919c675102948c64198788a453489c9148076a45f1094916c07724571f1c914c8330e311fbe41887eea44f08643b987c7049a1ad421352258bee183a792c035007a3c92911c769244320cc3e3521f8a92156c23a521d842e08a27d2c1970316068c7d2521b8a1214b290cc5f70c1948563799214a42f172c2208418a42b1a342ae52138d461bea908c0f70261464e1fd9192a41f07541f4814103fd48360ea83ed01920802235c69f0d36170a105c1db0415119e233853508d5482e27b92098e1e1d6a37ec5750df904e637886fb0dfa1a2c2ef85c2826704cc00781388817086c02185e3066209ec11f440988160eac20452078e361c2600487090e0d481631384548e9320c43a45203843a0d7c13b826aa403173411451ff89b614aa8fec36b23d547ee18483c6a3f300740bb51f787ba0f8412051f581ee05ea3d4c8270f5147ce14882c0a3e336146c1855ca3df20343e151ed906a1daa8f5c68b0d89463607b877180920cdc09a470d8e1a1dc204ec1df01391ffe41387fe8ebb1c443ae47e1a31a1f828f4c6210cd9479e300826aa3cb087413651e381ee05d2095c12b0232009a8f0c115024a009a8efc29105dd07d62b981f4a3bb15bc27051cf83b2473a8edc3d5080d47663e0872f905e1cba8ebc3d7080d47360ec91cc8fbb20ec3ee4821905e20823cdc68b0d491c5638a879aa3ab15ac1ee91d38de21bf28e8c8350f7d1fd641d87f48e231c443f047fb901e1fea387c70f0ff147160ec91c4a39f15dc8e6c3d503ed472e3e1880d0edd47263ca88310e9d47162bc91c4a38f1efc41a8816a38b0f8c0fb51c385220baa8e0c5f90c19185e2d386c08c2b18542d38616a37f16cc2dc866ca37b169c2d4866ca37717f436051b987a610028dbc393230546d610f8221078d46ce14882c6a3630ebc175474d906e1d328d7c22f07b20b028d6c0fd04151e4e41b8792a3571034207855ca3530bfc18f51a78d161aa28d2c50f095213328d1c4a909ed4686192919ca33f0c048cec29107b20f1a8cdc3db023e45fa38bc7170fea13da8ccc1f703e60f6c09a519785fe0d628cac38f0399464e0ed8161041546462ed860ca31f1da433ac8330ee519ce33985b10ce9463641688408f0b20b43c2518b81ee009a8c4c1db0419138e25784e28eaf20ec3ab518790861d7e407875e907320ec41c51858722460e1e88400a3030f6416147138e261d4a0fac1d9024207d28bfc1d903e9) (ReplayFast.packedGroup 6 0x42f4026930f0bea490a987d309214d4c361a492c4a61301ac07644e983660232272c4e50a8613a295ac06125694b86069802684db0f4c160420d83fa3dda087c26d1daa433c106810f25c2407c0c08281011a01047e49309219a066c82853098c3e429c140808d007e3cd40208fc9001e17d40308def20a2078c98484270f9e20343bd930b068a0e7c1d083d103e22952985c06125894c26275852f0a5a05dc2b392f58b161662970c181050202340208fc903064142087d0cf04da3b54087820c8e7f13ac27690d70bf247aa36dc05b09de07f421381530f96001c41787370195043e140810f203e06e40468041007e1cfa087c2810db6429c2fa806125c23cd4087808d00821cfe8618fc91e6a37bc828873f03c643344c384c503e615cc509473f9f923cd46f7905103c6261c0f985730ada14c2087c1c5037e43347e4905109de03cc01981e3084e1f2441a873f021e131486152e1807e037404690511eee07f495246db843a17ec135928506c24b82106d0bd0db6083497a53038cf2434297ac181011a01047e4819920a1083613c90a7041a42ca3b1d2a7084d08360c090bd1bde021c94a8763203e08348288199034e3f24866922901ee14c4908856d23311d8e0308181252a407c1068f3520a206640d38fc9219a03dc3b1922ba58a01f41a2922b21ad1d8e2fa80610eea1df441a87b90f7e1f4421384eb0a5a4b2401b90c2841b17d40308219030237bc06e90511eee06640d382d11f92433412580f70efa1ee43e8842709d614bc932817b07f6083236dc6db0b8a1d8c97a5301884a4bfe066927d0f954bd685e86130bf24b3a3b1d2fd203e09e485392f526011b6e85e876325fe407c98186daa60f15cc0f946db8db602144da53058d9e4352981c279214e4c0679a90b3217a021c04593011eee280498183b5075608141f989f323c60df419c89e0a60741445008401230a0f544c386a903c63f22980c5f500c20864168809104964a043ba877d03f620d43dc87070fa2109c275926502ee3f24078803300114bfe85e813b25fa4bfc853834925ef2dac97b8b74a5ff4bf43b18f35218600dc2fd821d04d20b2c30985d921a2118420c87c3101a1e3c85982f785520bda97ec13b217a09e4853834901164bce4f992f714011d8e01f90bd25e61d8c80f92f50db54bee12582f9246348c43b946dba50e1b6c86690d70dce17e494290d4a5eb022c85990a7140203747bb82d113a20fd420083af05d11d8e8538061217a0d24962877310661d8c97a52f98c2616ac35f52f5a5ea414297bc3f306da0eb420052f581ba3ddc0fe8212a5e700fc10e82790bf609ac979901f06d6435c36dd2870db64332979c5fb04f20874135826907f2414409d8def01ba3ddc10381fd159d4bc64198740a5df0d24126522989b648a486152ed89fe0d8c0bc52eb8666136c35552b5a56a4a9c03ec21900f94ba630d8630a5bb12cc2ae52db8b6a16dc01352cb86a64a3c96292a7a54e1f3a915c4ff02f5168626490d484db433c2d0826ca453174c86a5203a456000235bc68f078d16862cf805524521adc02a92e9253a01dc90190a70b4242ca901d0d700aa4a7403b87230f721f44947901f24061eae36a90bc8d6f1adc86687ab218516862d0859f0e4220343bd824b05960b4c86988118cf21a223d5c0550062174c03b92db21a91ade02a92e90b8a16842cf929d245e01dc38d87230e421c6441a87b9101a20cc38387d10ef61eac3c78741084e13ac35b90a70496204430646b7843a4b7410e92cb0d6e09a2965d29d259617142d0868b0d8a0d14128836b203e064496380f31f92136c355830f070548a62fd85f9214e435c94e9228a5d343442e790c2a5b71a2c2cf87230e421ee440687d10ef6109c95d84eb09de4b6c85352e78a9a1662972c21d04d54b8e91b8074a5874b0c85e52e1a1aa1b2c86b52df9f92065c828524f803a02fa03ec5f3249d01ee3108654800301ec000807ca5bb42f413b92d986c209aa8fac0310835204633c92d921a51a2631086708cc306d48fa46198cf217dc338426da19e186413690bd25ba429c94e85f50432015496f824b059601dc917871b0e461c6441a87b9106620443e8922721ae17e495d85b90d12169433090d30cf219c296fc055259b4b343b952dd80aa08742fd920304ee407c135836121ae4a3c968c7c7259b20cc38c92c084db015494e80770e461c8438c87b9101a20cc3e8877b04da429c2fa922721ae17e496692ba84db015437690cd253a01dc390880d0f1e1eac38d88350f7e08742fd92d1068a09b2968d2cf253a4b7496881810322067480f8fc909fe47d296ed29d06d6407c0c892d0a5b71b141b5901ea5b30b4c85952d78e9a1d6296ac299078d48de91b87bea5a707bc09b52c38dda433294dc1fd20a1186686890cf00aa4a6c94e80770e461c843dc880d0fa21dec30c8345258a429c96190bd06c20d7c86b928f203d4b0e02a90cf253a01dc39187b90fa24b0c80f928f03221c8440686190f561c6c41a87bf21ae433c1a292d18dc243541c185db0d160c3c96486aaa587015494e80770e4220343bd8619068a4b14853878f25864b3e36a90d6a58b08642fa824c8c33015494e80770e4220343c787230f721f440388619203e4a3c86b92c5214e17d430ec42709d61b0a30cc721101a1e3c38c8833259e)) (q (ReplayFast.packedGroup 6 0x435c1a28f7715e20e7c1d0820510570f4420348278c024b6226ac825217a3b5439284d5203d1c9676a92930b423b54001843d02ae26d22d0ced500aa000c21e85e91bda06042d08427084a15f4413871b0e461c8441a87b9101a1c1c40e877b1056429c10c824b253a0b4c1668825217a070c0de8fc9203e00b407980ef0012027c228849101261f7c41b87249057000c2f4842709d6209485e81bd203e13d486b860106c247ac30385c921a9209e0c08003087a0002412c6eb0005055e00186050516055c80f82871daa135602a8003087a17a41af806d09aa209427592d1084d20960de817b01ee4b7a26ac055000610f42f4835f037a01b42d089f3084e13ac35a84d50a5e14b40bd90d70ace03f430091eb09cd055e76a929302ad1de636880028e6f1c8c931860682af3b54001860505160a1c0ab83450e6d1d0e93187228e6f014400185e9087a1684947842721ae13ac30086dba3d64aba26ac1c309aa14b22d0c003087a480a26ac003087a12f491490c300624b8c20d4157800610f40ab8397071e31620abc051000610f44f9836121ae480c9474155837e1b6a087c4d50ab9000e0aa804d219e043c76a806500ce018c80f90a71eee08642fa80030bee17e486990d705b2123c27a83530b41000e859810f1daa278c86780030502184c2d5815500c63ddc03390a700ca407c02681570e6e0d4c86b4737868a1b020abc2d10bea086412787770ef220bc41387370e8641440fe815701951cee16885f50432123c8688825105620bc3dc87cb0eee1cec214824f029e033a4f1d0b313c642f2868c48f1e6b186c33349e382aa043c76a804d00ca407c03390a7261a1dcc419878900c6278a40fc835103d16861278367a54e10a20aac00302aa16841b390cc8e6720cc399473f905e20922d0d0cf21661cfc14081c50f4a02347e4803f21863cd42d085f70bf2434c38090d68f870aa42e7846125d1168686786130b8a176486882a908c216843e1880d104618ca915d23105e92bc60de92ec93cf007406d415582aa4b0a3d5c21925f51e960e086db80820232348c6670efa1ee441543178ee620cc38c807282ab0c5c85385f500c2086485981550f55168686185c50b4200ec20e4155a19e1b6c2ec90d1218616bc2d68317021e3b540aa81bb214e42f4859869101ee01043d2802701ba1dd40478f35106a00dc15484610e5a029a36dc317214e42cc2fa806104321b6c3d5cf7705a24bea36dc317021e3b540aa81bb214e42f485990cf0d2203dc3d2877310661e2436d860d0bee434c16982f88f4b01849154691821e3b540aa90bd219e4b3c0dd85f909fe14b429785670d7e1a2c34884e682ab0c5c0878ed5214e42f485985f500c2000c867901f06924c343ba87730eee1de441a8833105e209c3df87a50e6e1d0c0aa85c50bb6176486190d521a21eac7bb82d125364a040abc0cf000e107c0ab49cd800e05423d5c0dd20a23cd40c6803708c20e0c34c841c82ab0c5c8538061217a42cc80f930d0ef2209c3a1877310661e240878ed50bea1eac86b837309ea49d47e481c10082278c1a490cf0db6183482885b50b6e17dc0c690d302aa0b4c07892e113991eae18b90a700c242f4859901f261a1dcc41987890f56278e7bb82d105f11eae86785f90c1a0c5c8538061217a42cc80f930d0ee620cc3c4810f1daa1b6e06e8f3505f20bec16982a92606434a18bc6db062e433236dc00306cf10b486143178db6407c1b390cf0bf6087485e810f1daa09e4309826904d64a1486185d907f2435486887ab011a010401f8fc9067e3cd42d0831708c2061c4f3929513c51eae86a901f1eee42f46f781c120a2081c7e4833f03fa0c5c2048af086cf0d9c36dc6db0f56435a3d6c83b0f5a0ea236dd0cf0bf60874001836b04d609e436d4367a19e17ec85e836721ae043c76a8279250a4c12087c10f00050d9e85990cf0bf6087485e873f04f2184c134826b250a430c2ec82df06ce43548689243008200fc7e4833f1e6a0b142d0831708c20aa45d98bb5252b15bc23e5243a19e176486890d50b5a42cc85e8def011a037406981c11e6a0b140138fc9067e0aa407f85a1062e12cc5da473f80061b6e76a810f8862430a001c10f219e490c39f8067214e018c7bb90b305a217d4032901f009a414400190cd031e1b6a001d0b31eee414480f81fd05a217d49528219050237bc94a81831f92000c127834506a6435c2fc86130b561b02001c7750efa1ddc41a87b9105e1efc3e88737084e032c2758003259214b294ac99d252a2742952d29b25491cfe867810f1daa4c2485385f50e7e42cc0348f77009a4b3494ec21925791cfe76a901f25263b5494e804d00f21c8c39087b9101a1f443bd873ea57f1a2c35f473f809a407c98490a70bea109c037873f258a053c06a899c8e7f060498490a70bea3b54921804d25ee06f40b281b5219a3f2401680750e461ee43e884270e7e4afa97bd309214e3b54921804d03024a7403a901f0bea1c8c39087b9101a1f443bd928f084e435c27585f925ee4b141a286c50b56184a2d0c5db0b42430a97bd01f0e461ee43e8928f21ae17d421384eb071e1b0a94ac3fd040d490e921806700ca407c85e9295214e42f480f834925fa4bda988c5d90c4219e432a52c9a4524b22987c5ed091e1092921d24300d203b2921d01f1daa) (ReplayFast.packedGroup 6 0x48fe02d923d8bea0b443dfc7bf1bd941567b0905500b617a485e523589da3e0a902c43520a93f2e219905288431084943883b0b362e2a41dc83b000510860328379000610840458fcb0a5e479c91a8483240a3d5a91ac379242710246484fcb86f2484c8f39201034e06647e55213999a120c7bc81a7142d483605480268843108413c9051800610d421590c688430de403280030842022c828852f23ce48147e1c5011f8a3d5c7e19199a03e17d416887bea0a3000c8cc9050a40b0664900c409140147de8de921888430de400180650116140421990510a5e479c20484211eae0664502841f14111086215848321622814654819908423f0c8f5c2d10f55479e07b926502f646e61fd91a78b1646228cfc5f723d141467bc848320a146660d390d78b36285a86acf790dde3dea869c56d03e53dfe24184811efd433e066927f04954336219843521b11efe3e887bf0495430e2ff8268907710cc41d50bd884a42ce3e590a78fd21262828d0b521520b4402c85f504961dec3e78425107710ac862483780c24aea41ac5f3247920ce8d592429063180492b473b80b21cea417c5eb24e520b602c9280902707648cc43438bd60d0a407c5c70c0d20360ed926a901717b4867480983864aaa403c0532539201603092ca9007018498647f1842e48020bec1a302f91eee378921283d3074c0f4420183aa0802116c217045908ae10b822a83d7074c0f541ed83a607b20f2c1d303c9079e0e981e68407075410141ff83aa07fa127c219049d091e10c824684970864125424984320922061c445018503d63dd80f48ec31eec3b047558f761d523d8c80f0f61024e40780928f73203c3f847238f721c8a385c80d0e151f3e40687ce8e73203439c4731901a1cc2382c82d0e091f6641687d88f2b20c43ca47af906e1eba393c8370e4d1f5641b87d48f6720ec3d9479d90761e723f4c82f0fd11d9e41787668e5b20d43964009906600222d2c8130b4914fe405853e9003201429f47b5900e14fa3d9c8010a7d1ec6404853e8f5f200c29f43a98f6a0ea239ec7b107511ca63d983a88e4f1ebc1d440f58e7a03d2049c72901251c16393809280131c14004470b8e16002280fc5f500c2120c2124fc983b24c1a7bbc05b261d3c960e192ac9dab14849384df18de64952114c5d1045137be207923e9bdb0184924482580723c9240ec40d24091bf637886fc8efb1614906477987ea46e237fc21b23ed03fe0ee80fe8d2b1bcc34a429b843e0a6a134c21d04d1099e10e826688ab103422a41f183b207c20f9c1d903e507e60ec81f88483086c120423f843608fa11dc21b047508f610d823c84cb0874132462b8dea18aa37dc6f10df51be637886f88def1bc437b430d84420c3225dc40f097508e610d82388413076c104420f83b6083a103c1db040d1b6e37886fe8d9b01b48f3461f80da187a280c05b00c23dc2001c00300c237b485342c9873e0f441d042c5895e1402135c159004d0836068802682af0b141d782c882a714fc1d4881d1011030e01d91ea8007000c10680030ef242cc00180c32551054631086508187054c41290bd0186000c2f481570ee613fc1b190a706861b6a061c003041a407c0018ded214e054400180c30bd21b343dc877d258a05141354ded82ae000c41290bd0ee64aa2413c3f9233d1d4e3a983a9103b203c3da47c7861e04d2061c00301861de637490cc8ee7019c13a88268187030c0018825217a1de486b8773255d1efe3dc877c8ee7055c0e0804109b60ccc34592ab0266469c975802500460f8c2bc85a70b5204e23a0c5430a011c1e1ad83c682a7000c0a8c5cb2185030e00186e9000608340a990a71f92000c0a8901f255e030c85946cd800617a440e860681874b2c86b80f3000617a434590c30b9600ec06183450686434c2fe86c509d609aa1a1c2190685030e00185cb0bd2030c30341519f9204ec0a8434385a648d20a8c0030bd2430c2e5815104d74a4c2134151a166086400185e909d60544962824b068a1ad416986db21ad054686180030b9617a46f686d10f7d030e10c80030bd2055c40b8815106a20cc38387410ee61f1c0048151049e109406182cb258e018c7bb41539daa000c0ab806704ea209c86b92630006054c106c42f2185054e0ab8ed5038a09d4033882721ae08747e480030bd237c46f786cd21aa430c135901f01e613d40a98343068a09941cf83a107a20c9c1fa83c720a20b7c106426b8006055c13a8067104e435c36690d5038a08746f88def06be0994135839f074217fc1e8832707ea434c1e382df1eee123c35989f68f7f00ec3ba877d106a1ee43df87d10832106c2138425098e13042be844f0e4b14fc39284f6a3cf08741b591e6a4d708749358206a5274a7c3035275869a13d463452638dae4332057c577015d209e10e88268db71b6c86947ed906e1fb28f5c5cb252d0d86300836123d5490e90a855d01fa12ea914c0fb0ab9489e264841a849b086412650d1843217ac97750cf84324c3c16c92b682af055c85946db800617f436d4ed580061bac85e415782ae1ba400149e384324a623fcc53f0e4b1fe441888048e4317ac94e45a18132157226ac5cb0bce181a0abd0cd0e4a407c41290bd09aa429c2d08ed502ae0154001843d25820154001843d0bd21c8438c880d10661dec91392c5253a))) (q (q (ReplayFast.packedGroup 6 0x45648b980652402484c7a880dd01c63e7c84e9169087e033c89c81a723b21d943d38215042607840fd923d1ffe06cc91a523d807a175c94b83130e1b1f14386822aa46b1aa48f1830f068a0e0a8ecc03d0bae47448f69297083608ac7ff84bd061e476493040cf837245648b99169087e019406790f904ea0232067d11f019e45e490bc281011908560d38214a427447c900803d0bae45cc152921d0eda1dbc39791ef240a4a5c20d84191ffe12f422e81b3242245a40f080e1014602447cf5205885a45ca900c22322e6447c020803f010e02147ff8f5102ae0a944d6819b213947f603089e38bea278a8ecc1b3037244e41898ffea333111486a50dd80b20b442f587aa85730ae411c50ab84f609fc85550d58bae48748e5841aa1a317ec2ee8827a5ca09a411f88270479433e0c7909ca19b1bac8bc50c38856456285ec6dd22f942ae8559178a1670de41b9834916dd42c63759138a1571bbc89c47c7807a106c11584bd0f8d033e2f580cea14b1b8c8be43118e361c648f6867504564874125824d07960c4414783e720ab1c9c23ec79f06b111de23b854508f91efe2fa806105a612043df4c678076319a825c2e70bfe4792106c0f7041a4992812c2e7218533366668f7089b30fec1b8410f89b2043a811c60123f940661c68400856f0f1c04bc2b70c4a025a3f2c03708ba125c3f387e523a2488482a4fc780b63ddc16a92fe9f070c0419c4f818c0209a27bfc1fd09ea2cba7bed2b11eed3dee2d88650812f025c14d4f75a1823dc27b9c5cf012200dc15480a723b210627b0c2d100b2024401b845d019a1cd48e884190b3e3d5a7adc5f71f8d319e26284168f9715ac37b451f875e07da210c05d21a10d8e02c9198819f108439040c386c6030c067851f00ce1f2c7ad8f8104ea3dcc7b0818d24011f2e28f80670186406400183630186033c63387ca8237046c07f4f71806e485a3e5d0230bd2016c24190bc8a3f033c061836300063dec28f90251efe412c7b885f51eb601740018f83084e1f2c3f48f750c2a19e424d845b1ef93e0e2fb84f525f23e0a825c2811ee23d6c7b983491ec2063497950258a3e3dc40678ded0f961fa424c80028a3f000c0618363019e147c633c0030906319c50850218ba6106a7e1cfc3163e05046344fc3828a050c57e4c67999605140a18c67246a2c6a7bdcfc31ef63dc23b1c76304993dee7bd85eb06c63d6c02e80cf018640847ba9263102a19d49109277028a109a810cf5b1ef617ac02e8a1509de3de429790bf1eea2674931814f102a19d41264fc380060d8c067851f018640847e192352035408606780c306c6000c24180030a3e412c0fe8a112042081c1fb8c90a0430a1458f814515fa0e2c584501d942e42fc4ce501b936a2e240a18ace9f8726d45c4814516d5033e0678fc30005033e06180cf20a2019c80cc2791f0342ac046424f87560dda067c0c310760d8c001852f217e10ac80e90a5000610ac92a85f500b6000c24181fd21620b4406789a124fa1f2c3bb8429028a093a4dbc18d136d3d5e16890ce99b317e43094ad18bee184a061cad1018607143ffc08b08122dd23e6c20707f60ff413244c387aa45fa061c0c306c63d6c7bc84ef15a2166c66c40c381862b441b18003098648143ff877309063d5c3e6905321ba07f427a8b1e9eaf3d5c66547ff8006120c90944c386c62b4426147cda19a000a28fc483203242cc80f44c38006120c92180030906433480d40c395a206041b180c324fe3d6c7bd8f790bd213bc02f84270f9a1ffc28f8f7509861b5c3778f811f060d847b94f57a04213b481240c395a20d8c86a81bf24fe3d6c7ab8f7b1ee23de42f5806109de109c3e491d101863dd280dd01900b248f480d50d5a4fe43547b9527f95a2000c045927189062e1291ac3fb040d304618180fe95a30d8c001901d1f8649540fe808b15a12e562fc92f895a3120c56890bf17292fb6608814f17d948ce2fc92bea40b019c2fd880ca3cf0c1c07f501d8856407286bd2b1084d433624184ef199543063f487c0a17f162c10450bb877a0dda857c70b0ef50d8e1b190ab807e03aa851c45d0831415620c859f08493f1e2ec86790c213f0e2158f74999b471c9314421a466498a1b1c065000610841b18fc3011a4a1c0dc90bf1ee610cc241859b19993f0e13c8281215e428c7b98059090648f421590ba86c70194210800306c6023494381b90366433485f8f7321823f1c02d85e9090610943e491d1018642ea1b1c0650006108482a808b21560d8c13a84831ee50d8e00184831ef617a41b1852f0a5a12f48f38f751f8642de93185cb0076205c8e8841a86c73d8414280031ef2435c0cd8fc30cc2479c1b1923519b142ae93882751ee6430402d85e9084a488440a9263217541562108003240a09d40019055216e10d402d90ab0bea47aa939d0b31bd949c624c87e5244249c46f690aaa4e314042f484248e430164390526b8bd6092a931c5cb0c0d481621a90c0a16f10d47bd5055886a42da7e5c05905a2092c93f80ce8843000c21090551f9648149435257a54e4c2a902c0031ec2120c90292558856413a7e5c00308423f2a924c5d90c193f2e82a8f611f96120c5c2920584f2412a82ad20520a9485e22e9216a0ab3d842419054866b0cd426f52438a023de485a923d2151412e7b0904b209a) (ReplayFast.packedGroup 6 0xcb601785cd25750ace7448e87065a4af47a880cf05654af62f480571e3210f4956928910364af2196c239047a0cb42d4829b85360f1a962c03100f14b0e944881b00ae3c6421e92c18bd2181a95bc5b90b521aaa956c02b2553013c03b42b9a5524a2440d82b8a553015c78c8055256e015c78c92ad255145ee015807685734adc8bd82b922f2179c95ed26322b1085610a8078a5771cdc03b52b780ae3c6415c843d22f14ab615c917900ae3c6421e92aca563206c9448000a55f015c03b8f18a187015c8618f1885670acc1e352ada2f60ae48bc85e700ae3c649569299245d4ab624784811f3e037c8b44487a18601e215cc0571e320ae42439158a55301dc0158f50890f45ec2f680571e32015488f8e85006248bc03b84870916120438d871923a247b433a922113c6109c87c92a921be175c90292ab883610642b084a908d21f643da52a98bf617741398612a54b437c868c27321a14a7e02b8f19005200bc01690df1ffe4a6e13e85dd065e08fa94cc03122b14a068c8917d062a4a0294ac0571e320ae403b52938bae1062913c5ef0056489a940c5d50455428e2eb90a2a1ab17b401590d4a4ff0c041b8527d8f8a1c8c03b527780ae3c6492ac1a32139490e1a48b6aa46b15ac8e9522785b2484e03b9241049547ae2f690d5890248ba866c5dd0c25430e0cb909c9f97489c8be436780ae3c6415cc43122b108560c5909c819f0cb415c405780ae00fc06783672272071410a85e90bea45e487c82811ec3019c046421580ae00fc06783672272071488f821522f20a0407180dd011a4a1c8b48f9f213a019c822848303fa3f2c87c421580ae447c855821500ce018c87c8f9f0e4219d440a89b701c645a2528c8150c0d085602b803f019e0d9c89c81c5223e023413a80e301ba43e48b48f9f086a0d8a02bc05706ce44e413a90f9223e430c822805d050245e42f5827b21be3d4401a82a50fe21da433a929d1f3e47b440b90ab14a1015e86190451ea2447c02b916901c23e7c84e809103fa085403390f90bea20b210ac05722d2033c1b39139038a42740708f9f218641147a8911f02aa02347ff8043032a437a02bd11f1ea2430c8229159006e117410a8f9f0122015c866806721f210ac2418f60a19b430c8228f51019e0d9c89c81c5223e05540468fff008603cc86f8217054a002439580a6842b033c1b39139038a430c822806302aa023484e8fff0086060c10a90dea1873d4406790c322b200dc03283672272447c0aa92871ffe010c86f8157054a175c902876d0e5e43348b480e11f3e427404881e301454336249845d08ee2d3a861c3672272447c13d828104ea437c8bc90f90b9a17ac902876923da19d440b87211f3e29460709169136f10d4303436786ce033c1bc89b714a200fc06e92871f3e42fc84e8409208a07f45664a519ea2484c8b4915908ee11742158b82936f484c8b490cd223e09fc13c808b21be43e44db8f9f01ba3d440ab82a522b211dc10a845d17860dfc1c08bb317760fcc8c249b7a46a447c02c91ea86cf484c8b480cf219a48d488f8a511f3e120c4db8279011643e42978059253a13ac1b349b7936e4272565c45d170526de866921322d2033c5288f9f090648d41bc911f1d123a1c075803f250e41144db81fd00fe07047e58fff21f21e9c2fd880d21be4a14189833f1595294606e8f5100c6484c8b480cf219a447c528827f0116437c29882a5006a12f486190d522b129467a880cf223e1e9452890df02ae0a945a94a51a13a3d447ff81e3219a0de40678e891d0e010c3d385dd23b208fc11e90f9208a0dcc1ec834903e22942909d24322f6447c90990f9246a038c0708f511f3e024402c8f57891e3d5a921d11f242643e486692350bee19f430a860d04fe038c07085c521be3d447cf920500b2463c94e523d8cfa1832909d0cd04f217ec90951c78832471c3035235a46a17a48bc52358bca17d487c827924274a14370917ca40b00d4152921ca40300ec189822aa3b3010c13f9286a19f01741a4824ca157172c8ac50a58fde200280ec5e3047d27362fd92848fff0c041fc83708e6702ec23b44e3824e138a0aec15d01fd033e06787328ecb0b445aa40cfa2e6033c2169158819f033c86f876504fe010c2ee823f07b21ffc7cf806301ba023416383b7236e2dd23ffce871d12033c86f87a721f21d9413f80430bba08fc1ec911f05a21ffc8b480e323662d524dfc065037202323ffce871d12033c86f87a721f2120c93947a784fe010c03390d08ecb033c86f91732156033c86f804322e608f42ee85e3214a45e2399d179019e437c8b986e322fa1bbc2059138887f47b440b8606832b0244152803500ae085c07981e30146002439540cb80ae1ccc97889cd0195033e8ac9173085a45648b981951ffe1314067808b007a447c86a82a51ea2038c21f8b8a832b033c0df8194887f45648b98fff098a2e1c2b384e10a961652067c0cf208a45cc21f9169219e1d9221fc0cf208a45641119173223e038c7a88157213a0a940c79205137d0656067904522b200f42eb9173223e44e40ca843f22d203840718f9f1ea242740fe82a5243a1db43b38212887f033c8229173227206548ac843f0ffe1d968ac9173087e033c822821501ba3e7c84e81fd2039085624991590446447c7a8815708ee0a9422e89c0819f)) (q (ReplayFast.packedGroup 6 0x411629385670b2d40fe1cb8408a03314842cb4fff81b20bba7e5c7d90ea13d46021808c9e330fcc203840907ae0e2c5d44eab9f3242340fe903e9d0b11542ae47c7816e07da3b1c74d0e8d1ca683e81e31fd51c161f98385870a460a243c049047111fe1b3840888a30944174436787161852196ccff01923082188c56d23990b3e1088aa6859b15b40fb42b987e64062151c05500c2017c75542158bae4812109c1b324c903ce2ee80cf808608f2027c04f00e5015e0ce92010ed60002003c007065a015c2fa90f904ee447c079821280af0b3c1b387632532033c861832d000e030402b8f191d0a0b34822911f22e6084c13b90f9042a085c38d871923da19d4910921d2616109421382a3053e0d441a7814b0e521c2422887048427033c02b8f1921860d9c94c82cf0ec6411488f91731ea202541118007057244e4141819100d60b9c03c80db0e3a07ec3b38212859b447c079c2b9019e0b3438c867524761c6c8f691d101e63ffc07b8069059e0d9c3b182232532430c00380571e3245cc7a88095008a036c8ac87c7036a058484e42cfa53e1d8a166c367253245e2079c7632532430c196800700ae3c64742836721be44e413b90f90bea0b340798311090d03ce07982b9065a17dc7e542cd81e60ae419683672532430c2fb80571e32061494d40f38572033c003832d21be44e413b90f90bea447c1b38763042e4a6486180c100ae3c64742867d22d201dc91787ab0e361c6438e847f059a0b3c33a878d26160bec15282a3254a03cc1a787090e0a1ca2952c007065a437c89c827721f217d41b390c32532015c78c80770ec63a14188929f8bae456294dc0790e3219d491d92778ce216a430650df86ce1d8c11192990572033c861800700ae3c64189819d00f21c7c3d4837907060d1484ecb7505051d8e86f80cf065a001c13990f90bea09f489c92992186015c78c915908624abc38c871d0cea48843b3923b2616200c2138345208a13ac3b1927703f6084e109909ca533015c94c8f18a31701a48c5523ba186033c15c82cb05ce43e48bec5f5049545e686192aea2e748e490250c380ae015478c432d80ae3c6402a832ca15703e4186432d80ae3c6494c832ca0970a741794b7580d6412a3b8c4db0ee1279e0a782128ec701a44f3817e865b015c78c9179087a4abc8bc90ab2585024e2c6820a800f001c86f82b9065a45e42fb80930baa1d8a049c2b9065a45e488f80cf204a43e42fa80571e32014c1b3800721be00bc861916900ee1c6433a824b059a0b3c910842726161c6c8f6922f08fe08640608e85247608ac90282a305fe1cf41d48b750f42024c204800906f2052c1ac50c3857217dc33e86110b8a430a196c0cf000e437c15c902521f2015c78c80530659430e1b380571e32001c86f802f0572033c81290f900a601dc06f871b223e3d448f69204800f0ae402b8f19000e10f421b917922d242f62fb85dd216319f430850218cfa03ba743c04701dd001e15c8007253645e23b1d28522f91b8e2649020820b13ac1a28762800f015c78c82b9019e409487c8053218642c40038fff103a0cbc8be85c922b200c403c871b0dc647448b9841b03861a644d84007a162430c15c80cf204a43e42fa80571e32014c01680790e361c649108ded084e001c19890bc800f15f402b8f19005a474474382b9019e409487c805301821974742823f008e45647a885cb08363dc408284a9000e1ed2861d29f21863ffa94fc81d21791ed68e88053043200c42e5870908361064228856109221c443da529b8bee4332812c06b20494a063d68f9f8f220c7a067c36700ae3c647cf804f22b200c403b87190cea033c87c85f525014a562dc86aaa5034a7488f5255808e08f2853d28900ed3a262ea831900e61dac11547e980924a6a067c7e922f23a2489c8277019e1852744c0571e3249543f491791d12437c7cf80cf057217fc85347c78bae1f1a912c58d23113a263f49179019e3a2415c468f8d1e0c32853c0571e3200bc02780730e3647b49404e898bba3a227e5c5c50c193a2613992249167011496940cb83fa032a082d1d100ae3c640158e870e5a08ec14e80a322b2172c20d810d020a22cc3844e878b8a178c7e59158903b01242f18337047d1fa68ac85e900ae3c6421e8f9f009e1266018826780ee4a2440d9262819f015c78c8f9f009e033c24c82668b471734902449980ae3c648ac844900620d6e03b928910360b862f492628567026440e426780ae3c6402782b922f219f4139916921be00bc94a871d0fd2456422184830931033e7cf911f0572033c8bc867d22d2099c89c80571e32013c24180571e3210dc94f82b300ed099e02b8f19009e099c0369045086e120c0c880010567429c38e426780ae3c6415c85ff1d123a1c13482cb05f21e3c9449295005200bc95240cf8dd6015c78c82b90bfe013c7448e8722720acc13392e505ca0b8400b800b065a437c06783c7064a0c342d5823e856744e402b8f190572013c7448e8706be0d741ad904505660b841e392c700524b2486f804700923d448ac8fff012211242e580f300ee1c6c94487091036168c30352c980ae0cb478c52c7819e44e295ec78d05e9033e02b8f19009e0cb486f80cf257a3d42196c5e9087a0cb2159c35b06ba0ae42ff80571e32013c1348015001610f42f482b321be) (q (ReplayFast.packedGroup 6 0x15ac78cc64923a52e760c08211173a3c648bc8f51154a1f1c2bc8ce09ea3060420484a3080e45641db83f31ea202dc204858707e229cc5448141239a1e8c3af90f8a39b0de452a839114fa1acc8cb4f5181d603bc160806304f63d428bcccdf213a2a9a895c6b306b143e610180c915413c665c98f190ada325a84ec0b706211d763ae84909f970fcc2034f19973a1f1c5c94b9d87a60f7c5c9ca93140208445844b078b16464a518c6b90f6f0bfc3db47e399c632643f0c3d722b114d61fe909c89e717f435f432d8192161433284910fbe1f8c38887af0ec2210410184f30e050b5e24f84931e320a841e98fcb0f8e0b5c6368c7b18e63234548844f23a6160c0e9856522b24974203862d17e62c1c1f280c90cca12443ef87e30e221f543d787611082118c1018703082213cc640901919090b5e24f82a107a63f2c3e382d7065a14d4249915924ba101c1f28a31203215945598b9d14910cb61968aad0ac633aa196c5610aca2ae216bc2a107a6127c249832d22b2497420383e505ae33d46758c191676113c2c180c90fc10b5e15083d31f961f1c196849322b2497420383e5172610241bc90f90f7628c480c912b15662ccc6098c4719f21acc2c383cd05fe053c1ac879f0f461e84393875f107e080c16b8702a257113c5ce8b23083e2cfa5ced12b01922e72895c5850fc22e76604841f18351f8635986650fc12e4e67f8ce31a0e40645ce432d85420f4c20383f707ea0f9415083d31f961f1c24f849308122e4c1968b4716522c8c59991d3089e10442c1862d2476118a5c9c3d322d22e4c5d486fb23a6193434b862d22561994607844f0822118c3eb87ef083e306c2c485970a161494268810913b544ae6728411097a1acc5cb8391072e1aac62381330d1604347f8432d854210241e983f50ce63f2c3e3849f065a333c6728ab3082242041088a2b072e2e5a196c587054210241e983f50ce60f941dc83b71f961f1c24f84932256027c06f9179089e473419691d30c5a11a491dc7d3107244ea8e6c44f1f26124420887df19c61f548e991838c5a11a28bcc673155a2f6460785890192165c7b6852504222882895c587097a0b0416385e1225645e4226844f19e62f6437d858906624854355517989221c44420913b8d661c0a895c0c1065a039420586fa9f970a841e9849f0926157c2b3856b24ba45642038d0719fe33cc6718b4717260edc2c1844f08220cb424887df0faa118c232809f0c5a0b1a663c10703d12ea65d48ab29463127c80c8bd885430a841e88f19093e124c8ac8a310ace1eec80c925d17b233fc6468b4717263424227858307d20cb435c87e189221f843814bd9998e339420f8cec97a304b48bf4ba98cca29e2518c2a1146215ac204839117512e7620f8d089463124c24f8f1905420f448ac8a3119e6338c67f8c8d17ca341c5c98583089e0fac359856108221c0c41e87d508ca027c050831115892e4e67f8665184128c61e886f10df6474c34e86a10d2e18b432a85b10c461884360860d17a216242cb850b0a4a28c46368cc7199e33548b483eb0d66113c2b085831d163a34381855d107a129c3d74a31946231ec6728cf514561acc208837f22560e445cb4a3194622e746398c0f14421acc332837f22760e445c94b9d889e2f62518cc19190228c433286b306fe44ec1c88b9c97b3158420884630fae1fbc26584a70aba395c3808e4e97a32f441f58bd9198e333c66d8cd522d21acc22785830ac212a43818e8b17bf1ec44214bd997be339467c8cf50d6610445ec91570a5a1bac1c9912a97bf107c6808ced18361044359866522b52f466368bdf18f50a8678c849f054215ac1eb86fb23a6177c32a85b917a21aac63d8c6d0ad640645efc41f19092f4615083d7093e15ac37d91d30bbe19542dc8bd10d552f66208850d22a12f46150856b20323c6415083d70ad61bec8e985df093e19542d885b90d820fac8ac862117a2306c5ef8cf9189e1994147858307960bfc359917897a33c6415083d70ad61bec8e985df093e19542d885b90d820fac8ac86210d2e15fc35c8fcb0f222f6420f8c3f17a230248b483cb05fe0a3c8bcce8b0f6f1edc3814bd997b2311c1e582ff06fa0c7c080917f172e2acc0838409072e28aa7e5c6b90afe3c6415083d70ad61bec8e985df093e19542d885b90d820fac8ac86230de220e438191691f96107c6094fcb8d7215fc1f588390e0619945ec8c47051e0f2c17f85130f5a0744738858f1f9545a66678665181145661fa8406a23f0fd41774fcb8b2e3e76269855c8543127c1508cf29f1715b426142a197ca127c32b8f1919fe113c6468c5705fe0f2c2c182a1158a15b41ea81f722fe037c0808fcb0f220f2c203840907ea0fdc1bc8c210ce62d1c18d866501923e2c1538f9c9f970fac20383f507ee30845a3828f03aa1eb2150c3cb092607842b280a11f96341c2b3911f08d20a843a581ed0202041c51e8527064313842a585968543159c0e98f19191a0fac1e582ff0f3a1ecc3d684a705420c842938521081228f4684837922731acc0a283588643138426f81010d2e07b48e48320a23f159c0e983cb0fa61f6c3d98755094e07b40808107147a149c27050f983a6075452450198b1240627e5c56119c62b1420880a121be3f2c23250df8796158405090c3821a07b284ec0d9234d) (ReplayFast.packedGroup 6 0x1fc29a0c5490ab611ec15388db267a353c22d88e91aa54cf6230845f267a3902474c67d11d14cfe02a9172a67b0a9c47484a311c94cee2d6933b0552236c2308deb047a09c41398d251c9210f446b533b83ba07646a78d470b9e08f4137827104e635346868d590062112402a85e90c0e205c40d91d12512106c03c84bd030206740988d40a673357c6ae85c71a9635246a78061085e0d0a99bc1dd03be233c4668026a16f0a9c6a350a783be07746a785e7043a000401385ad047a10bc13886071a1a206c0188055214d00066a78043009234346a08449216e181c264881b1ac24a242f18001033a353413793348f7715c41ee87baa66b0cc411d41eb814207aa999c251071e0a2231bc6370c86170a998d1c5008a2e320b7c16b02de009a3f1c3370fc54cbe14b82eea65b190431a85c2a6571a7435085c2a6530fec2c6817104154c9e2d985a70d554c961fd8161040d4c8e2c6816304114c862c6816304154c161fd816d040d3c1689f84311e0901ee33d807a97270a94191453d84a20bb2150d305054214f45c992ef992e15b49778c9a874709441d1531f810203b298bc4a90a221332982c2a119364c5c150853d1726325c2b69304a62f0a84971d2e3192d4c169828b8c8a7b0a8429e8c96971b15e45c652c9875e0eac96453138af24bbe1f186faa5d3022c07749d18af24c5a3f1c5e30481047e2bc811e85e30e3c12b828285db0bc41db82ec824304847e447b187b6274229ec2a10a7a1f8c97787b10ad6326a3d8d31f25d2149c2928c93193632545e08581095202842b281d519220fc4358844f0f621ecc421874b0fa61c0c86f8481185611a41ee9312a63f323c24f8c9b0b32153464c931d8c8e11ca977c2a10a7a2a4c64d9055185615b40ea83e3238a2e340fa80b90202324c64792e30b2a32542c084a90ac21a64977531b89521eca98cc25106e54a562b68598a4b702e423a51cf8bba09028e6c6b1261941562b6919a823f047c5c65049817247125c6c3e322fd2e2e05c81f28b2b16242928594854314f4150903f171641541e88b8d08120e341bc84a32092166a8c3c69919ad415615092f10a7a0a845c5903f171a128c15c84090b360de4824c1c50a4a03b40608b6116d62e2480cc2ff259d2e3681f8b8c99c70e342044b8ba07e2e2a603c4b701fd2a861eb82b894e70f5c8e94a158b0e0fc435c8c06942301ac13249f38a4e166a4e8c11f03e11e1e2f0823c86371bec8e982cf8bbe4a5432a429f853e0c6a150c53d05421e1c1678a188f0f14f415087e30f0e27442b589f293a31f8c29e87870542102425185990b1227441eb89f39552084450d49d18a7a161c1f89159080e0fcc4f989d104223f0c5508a730d6619948e6925b0e0527462c383f1142228544e886b301921994603c14f15131c0c8c3820285431f8c29e878707aa15b48bf8a890df64c1425182a09513338c1ea856d22fe128c8ac8409080e166c2cc837907e61624296812d15112f3e35a9048951331bc6058c4119a2337417f80c9259d1e1e5448a17179e33841ea83f103aa15e437d91590812101c8bf8c0706f20ccc1f9828f187a31ac1e586b302820bfc82a42db8f0e0b6a544ca1704222a924f9c9f304222a2239ec7a10e791e1e3af87869f970de4204453d8a7a2c927a8c56720312c861c884088a7b1f8c56f853d079e290c1e58af30af22c241eb917f0df60ccc2044b1b8bc6178436d4afd8172473a29ec53d16122b961eb86fd0c8e2c8a29ecb190a7a20f458483d71f962bf41f586b3080e0fd45728b1b1ea21c0a58dc665163514f658483d70a7a2c8437d453d8a7a2c862b58b208a7b1f8c56f8b0916421d341eb853d148602842b281ed08124c644ce810702122bcc3dd8b1ca6330e5c567453d87ae4c4c34b87ed0faa47148bf809f02024c6458e85610a7a1334285850f0b2e162458f453d8ac214f42548469163e124c9835319a2fe04043c9812117a226745798381063e0bfc20383f315f94c5e1f191d2a62b0f8c0fa53138c5a474a987c38f05054c36254850f09ed4c2629693078b121662982c5990b361624981c4db0a594bfe2518598a5fb097493446398c8a18e42e152fb810a03ba7a8c58316351f8e3f18b210fc62c241e98b251ea22c8a97cc3d3080d4bde1c58400a5e708bc1818338a5e30e4c20447e38fc64bc2977c50f099a4bbc3f552f1992e32649768c9aa5df1ecc2278c90a5db0f847a852d981664b62974c59b25c7128c64c52e1845e0ce296fc5fb0c194b6605580268fe708bc14147158e2a1fca969c56b0df54b462278462a59f0fa42c0814f0d6a080c1ac92cd8f421d6a964c25325914a961ef92a4a59712cc07f52c981ae0ba2963c5890b2d4b0e3aa87f2a55f128c2cd52a58ada1f1a94fc5850192080a94dc5e1047d337e117833a973b0f4c8ac47e38fc62e741e9840708120edc1c9839719c2337c8b4c649058e0b0c37c80b32039427605b91c48fc72e7484e87e307a60ae4204839322d24a662cd82d789460b5a8b4c5250a4e06f4361865b22d131a63598c68a2d331bc6208cdd19ae1acc0a7869920911f8e1e982b90ad6474c3248aa718da1f8c35982d70812166c1c985250386149c61f86c319aa45a4339810d200148ee2c485250b2d43e6093833c973b2e7487c8a18a2f3018c06d50f987a62e7450b8a1b1ea3))))) (q (q (q (ReplayFast.packedGroup 6 0x15241d886db17c918ce2e892050eda208447682a90c6523b62ed85f71399239e00085f705520ec41e182c70ab6152447385dd08f623b44e6d23d08bd23b61d8854923a62f5a473c2a907620f0c163854911da1b6c473855b0a9211ec5eb48ed85520ec41e182c70ab615242ed88e711da11e40018437179523b62fb923c91cf11846f548d983be076c17380da903f01c4072473f88c23dca1afc82323de106217ac4c906322ed2000c3c300020b2c13383b1058e0d7c014873f05ea34340218d4f216e351c2e788d885eb0aa417a878b103e47b43e182291a4a010c6f5473f8ab615246af8d37055211ec3338e4e86bf0004165826700520d7c85b873f0ba2236690e92bd0ed920a62188e4e86bf0f0c1dc800105d6099c1d882c70ab6152423d835e901f1f3c414435f80920b2c01481db00aa203c46c88df05520bd43c5878f103e4a243e180731b2606040c2819d1b6238cc1af927a91bf10c46a748d980ee1c6c38e91d10f1a0bd41548d4f1a82173c3718d61214e356413989cc901f357c72782a908c22d3c11a825104de2ecc5dd837d1c751cfe85b8d471bee0bd43c5881f0f8637aa000c0010c63077c0ed80db01c9179e02989e280030ec41e182c704ce00042f390b70e7e351c2e8861b005248743b688210f1a18c422f80e1101e34fa39fc5490ab6099c23d83b107860b1c00085e70c3642dc39f85d104521db4410878d0f8618c422f880f01c235d2407c2d505e91cfe6f5866788c2021c5a745e7a16e37dc2f38d5f0ab6152423d8e4f08c22d3a2f3c5d11abe08a43b791ef1abe00a42ad81d90a9211ec727846114ca106420e84311a6e01040448da102122702000c26707620f0c163855b03b21524024847b0002393c6af8da108c20aa453281e31bb911662fd8268800315242ad847b04ce010c1d883c3058e186c2f386671a9e34342e784591a9209a42f285fb00023562333c2a90cce11845d5866517a9199e1548d250cce37fc13485fb1c9210f45a6466785a62d222f3c049008600a411a866705521cfc6928d930bce37fc16985ef00a60bd4918824a8bcf09bc1398e331c9206742f3843d2562203a39fc2a903b211842e787c3175629945d9882305a647bc20c841d021a362c68882730892366a333c61b0086353c68685cf08b235241398d590bce000222cc1df03b60b4c2f7805304961ddc39f866701b6123c69f426787620f0c163855b03ba0ee42a481df08b2236410d822311b6237c013847b11ce099c154933b1abe353c6a4933905d60b4c6ac827f1a1a10c447c42678a92156c23d83c303b20ee46ae8e811c9a099c1758e0d05a623f4050887484cf17b401b827104e634d4739843100aa099a473c3b107860b1c46c81df03ba086c01385ad0482236c1dc88e691b311641d883c3058e07741dc854903be23649a290b7267e0bac10e802723a623b299fd0b703ba077c99b934326823a046fa82d31c1a087499f8026a6834cdc0ef81db01b607740ef933d043a4d040135343a66e077c0ed8d5f05aa036c69f50b7a68642dc6ae53458ab6152423d5343854a0aa46fa533da67a0b541688e0ea67b156c2a885490aae35ac16991f0929f077c0ed80da91b30ec41e182c70ab6152471388d91a95242606d8d6e88b30ec41e182c70ab6152422c8e271a96237c46cc47b1bd20aac46c84611c31237e6a58e2707620f0c163855b03ba15240ef821b11b6009c23d8e1908c2253c21784311c4609fc68e48db83ba077c46f445988b20ec41e182c7267a156c0ee854903be236c15382a91a8e086c013847b1a9e242422f8d53230b10ac4a749098552353c6a489091ee301842fa80e11a1a00c421888e8921335241e183b1077215241748d3f05a2474c48448e983be076c06d82cb2425237e11e821b0b5a009a46dc3b107860b1c99e84590a92156c23d8f7111b2117c0ee83b903be237c46d821b004e16b4456824111cf461446948db83ba077c46d8027115a23a414348db91560a1c33e88e691b307740ef88d911b6009a22fd34308be116c6a753439aa6118472048df83ba07640ef81db01c24d1401388df11b6225443888ad11ae022c24a934310a14d160ec81db11ba224c43788d9115623540458495109e4d0e1088dd29ee30f0c0ee83b903be076c17493372682009c46e88931ee223629a0c1db11be236c44a8f71819235d42308d3e88b30ec41e182c7267a07740ef8459004e3934706821b1bea357410a87690cea077c0ed85f500c23dc222cc3b107860b1c99e8e0d1aba19740ef81db1c9a00dc2fa806108b237d415285d7243a4d043b444599c1a01842fa8e4d006e16b40ef81db047a090422c8e7304fe34d421880770e324d0633a8f71a53a233e12592b91b01116670680610bea393401b83c303a207641dc842f0b964d049a191ef0f9e106c20c8f71084a109c2b08459095215f43d787df0922030416882e910ea028446753438bea1dec40d8721136e36040708e62a683393421786051c1a018401b8d3505120cbc19880771b3e3a0c38d91d10dc54cf60ee81df043a009c2d6933d1aba393401b93411bea08f413882731a6a39cc224835b80aa0d6a9a0c2a5267f4d047398e4d0bae0a9401b88ad04f234d4218933ea683393421788d6a67b15242ad847b26760a9c2e888db267a353c01e93411ab21fc62f4842f087e) (ReplayFast.packedGroup 6 0xa840438acb1b9d18ce0ee81df004e076c15088d5054a371a052c0010bb218cc052494f87860ee44a74d619a92487c6a785f500c2077c0ed842b0f7e357c9888d5924c6205433a92b9049535361d885510772152420385991289352e1528dea999b10d466647c18fca156c2a4847506b600040ed87c11a9e10ac5ea487190c6221c10888a28f83077c0ee821b0086009c2f087c1008607646e7887104f608fc1978d9303c621b2438cdcf076207641dc81db080222ec44f887d0116084442d47e586b600040ee81d90772077c0ed8dd310e2086c2f08043004e39043f2823f10da2244108884d112b46dc45d47e583b61f92438cd5306b6012c1e181dd076207640ef81db0582000c1528d4b115a21460458d4d004e2254438821110a135360ec81db112621bc108884e915b07740ef88ab115a009a6a5c1d90082021c6cb81e314951f9e16086548fcb09fc72f8497885e0a82053c42b006e125c3f287e7000a1cb40534d47872a0a0a6a0c5d90cf24862688c4811abd2f5e240849697ab0a846a24bcb8b8e1db21adc35b01dd2f0e03b924113c50c5e029831713c518c61528bca86b70d6c3188d311c9210c44e04bbb9a92383c4748d6a929f0bac4a74837805600c46a74631906e000433f85d907860ee431892df05d52ed62188dce976709f430a4baba31e278a41bc0010cf6467c41b48d9887610c4722483780020d6c0258d591a62392401588371be608542eb876f251210c48b992ad00a635f446c8e088fc701243f148378cf6178441b89c183b6260e1508dd6906f20dc90c8d30906f10c490c8e4886b70d6c21e835b06c310bc692435b9212260c015835b00aa01dc944881b03b60a846ee84d51b9d0d6e4848983005617a402a80770e324a2433a92211036237c275835b2582172472989c10dd61b447198e570bfa20dc1b08dfe86b724244c1802b06b52e0e2f48ccc969f16e432c49c18da21b7472b868b1ca5260e2f480550932353a4aec2a11b9d24260ed82a11a290d0e030834291d302442478fc691bf015421348cf8c4249123f8c23705811ea63d48e18809738640258e230f5310bc004473783ba077c2df92668097352c2ad81dd0a92077c0258737004e38643d48e1d08ea1f0622e91848f53012c38f823b00011cfe0d480788e6f012c38f800104760ec41e1821b058216f410e80010bb2352c2ad83b90a92387470c847508ba195433c8e2905d623ec332895c8e571c6403b471f83ba077c96d463387860ee40ef81db0bee17ec17580da88f719fc30a42678b621962025ce191a9600041e183b9009617dc2fd8e291bf20bac1338d1d08f6387490f845d0856021c5c1447b8cfe021c30a426780c2077c0ed8431244e2422025ce190002352c02580411a3a085c1338e288097000410b8e190002352c714804b00863474133c23b1c3a110c86a423b8bb219fc306404b809600042ec80870c25085e2ec80a58cf21832004c1db05423732000c0011c3200046a58e2704ce173c2308217055637a40218d1d086201246c780431a3a00a420c87c10f8a1cbc391823b00ea001400480a4847701246c780431a3a065c6e642178a92156c23d80011a96389c230826707620f0c1638217008634742188bca842f15242ad847b0002352c713846104ce00a41d883c3058e085c68e8de908c2173c114876f23de10c420c421783b229940208d8f0013078c6e6400184ce0ec41e182c70ab615240008d5d08f6393411d8d35008642dc0048d8101c2398c081c45d08562f2a004c0431bea175c10b80411b3e00a40ec809100b6376c0f180a3010a1cac398898300121dbc081822c8707076c173c2a11bb508ee00083b107860b1c1338e4d1aba00a43198df5009208ec73983830892077c0ed80550bd201dc94480db11d2206c70684d505ce3a021c1c00107620f0c16382671c9a00a46ae86331bea012411d8e730892172c39b8d80847739342188e4d0c6637d42ee8d9f0cce1c6c38c871f23a219d43d486e31d06015439f8e0d04e617ec11d933525ca0c3c71c8345033a0e0a39fc1df03b617d440388ce8ccf015403b4633842a1dbc9448055086201da2e3c78d05f501ce028818500e50bd604880a68003171c1d883c3058e099c00082f50552156c2a4863308c211ec1d883b9080e2f0a319c3b107860b1c13380010b8e349417a82a903b201043198d931b9e078c0438a4a8c6715242ad847b0552199a22fc2810c290efe2178dd685eb00a42ad83b10a920efc6868043008211ec6a790b71a8e18cc6ac85f705ea1cfc22f928501120a044e08d4d06720e045d9473f8bee19f48c842f59a82351c6a783b10a920efc2ab8d610682139c17a46338b9e1fc22e3c6330002099c014873f1a7e171c6ac85f711be00a42e38d5900aa01dc38d871923a247b433a8bab169e09cc6a485f525392eae6a385d117552d3e01480491a9e350437192851ac11cfe014873f1aa610dc5a74baba16e48746a34b4f80aa077c0ed80db05ce35242fa88e88e7f253c1738d491ee2353a319c00104ce00a431980550e7e171c6be894f05ce38242fa88e9139b10c472445c780aa171c21e85e925751cfe4e68e4908621cfa4e6c5c7087a1cde2f487372559239e03880ee8c67099c01488e70ba218cc02a917311db10c421b8e408c67239c00083b10c660aa41e182c70cfa)) (q (ReplayFast.packedGroup 6 0xb9a000c0e3000122b62eb803d247248721c1c38308563932455cb0d0422281244ac0d7009521d62c3820090b3002c06d4851a1821062426c06b01b51f9670e8e6513c6380a3e0c18b062d192e2178d748c7f2e145aa80c9159d140624182fa86b72164108889c85f7156c2a885490aae35e424091f0814b012c68e80a51a1e01ac0348d191a260d6c280863f0c9609f4690880305f61dda325cd1d0a0234d46868d1704521db417dc78d1a1a34d415482fa8c7f012c68e80a51a1e01ac1ad8501009a34d468682a90c7e408430a463f9a3234741b08d368a03012c0528d0f00d634642fa804d0a02346468e8d370c670b4c3d545019a820d6a1b0c2d32456278a1adcd3103b6040e68a83610541029606080e480f719fc307404b80020d6c052810300960f0c1d883b900f6140416082330462192c31f821b04e21c7c39b85c301c218ca280c07b00020d6c0528103009607740ef85010436010c13880270e3e0f0c1dc80e1094218ce24f82e90d124cf4481450180f600041ad80a50206012c0ed86330fca0a8428087c1054a03846b48091085e016c6f982791a82379c6fb85f51ead1f060ee81d903be076c04388508a03012c22b835b014a040c6f587c101c200d41e183b91aea0bd4398876f0b46392413c82e91bfe0b4428047e59b9e012c1ad80a500f618cc22b80371b8e0a9410a876d0e5e0bd43f247e7807a175c46d82148fcb03846b346339a8a0d6c05281db054218cc0708d3f00f60004081804b07620ee404384a10e3e1a246af83bf05aa0a04247840117f518ce1ad80a502060f0c1dc80e105d209e41df407b86b6040c043807a877f0efc6a74497892e10bc42644979c9210e4722407b83ba077c03d85ad0b5e009a03dc00106b6029408183c303ba0ec40ef8497004e16ec03d867f04fe1f9a03dc63303be077424b802700020d6c052810300960ec41dc87e500f621d413a82710806234c3e082a51be610bc49a4875878607641dc82eb01c24cf443a9337014223f23f2c1df03ba125c013871f00020d6c052810300960f0c1d883b9058209c43f288ab1bfe22541758e4f01c20b4c4568d748fcb0f0c1dc87e51c120f0c1dc82eb1cee03841698d7d115b123c48048ab87860ee445582eb01c24cf421788f891571c7c44ac3c307721f9633d80e105d21a22319c1df03ba125c01385bb00020d6c052810307860ec40ed8d4f0fca0b0413f86328fcb353c0ed86550cfe18ce6ac842f17a9125e000835b014a012c1e183b103b20ee410d821d0b7a0b0432a807b0cfe0bac070933d266e23dc43988fb0f8202841dfc42f1ab1040e319804b07860ec4081821b058222ac3e0842f1179040e319835b00960f0c1d881db0fca010c1608103077e125c3e043bf83b2076c5638a4b042202144d6410387620f0c1ad87e500860b04081804b112a35146e782a5077e2d3244ac0431b8d1f960ef81dd004e16b41ad83b90fca08fc44a808c91230efc6e747e58c66012c1e183b1058222b456587c08c6718cc0818d5900960f0c1d8821b00220b046f982a5115918ce3f28632909b10b473547e5820635641ad80a501c235f4000867b078607741dc81df03b6375c3f281e31b36010438f80270d12224417481fd04224b946db884d02ce084a3f2c1031ab20d6c02583c303ba0ec40ec81df10da009c02182c11be60a945254633820635641ad804b0c6622c40818e7700960f0c1dc82ef1afa0b543f248b1814a03841ad47e5820639dc6ac80a506b6012c1e183b101c209a46be871f091e010c1608df3054a2eb2319ce7707860ee470482eb05a607740ec81df149a22c401380411bae078c6cd4103814a11ec00040a586b6000405281030c661f9472f82791eb51f961ad80a5043a18cc72081dd03be1f9447f8043004e2b2e21788be91ff18cc6a9804b014a040c3f285ff04d20b2c00188c18b461db43c682f88fcb0d6c05286331c82172c6a9804b04e2000c90291ed102e10bc170463386b6029402586330fca09e413888c11c9237cc22e8037054a175c90e842b11b7472c20c48c1886a2e0c6f585e9087f168c2e6843e8fcb02943f281028c67029408186330fcb4094075463386b602946a781db04f235642208bd48207156c1ad80a50a92087423a863302060ec41e182710582000404388da820718cc0818e5f1c82076c21782a11ba5040e1ad80a5043a00040ee81df02061784021823f0e3e009c97287050fca230422e8d111271230647f89388fcb156c2a484751181040e025835b0c661f941e183b10582156c2a4847516a2344408188ff8902393a46dc1dd03be009c2d685bb0d0a19523f2c29d11b623fc3f248db8086236a47fc7c111fe11046ac82a51be523fe3e088ff1a222e1247fc2a508ba37cc6fb8f7517ad1f966a982a500051f066a58d4e814f120422e80a68c6702942fd835b04f20004318c5d90c25140628093368c33188430c4501810e2d22052c7e506b6012c1e181dd0772077c6a680a505d214046a48d3f09060b445ab88ff010e009a280c3b907860294174855b07621f0416087e50096152456584750c6611743188de70a0235a42fa848301220b449804acb885618ce6f58d751bfe0a9424182d1175902966a683b107861f0416087e506b6012c000855b0a9235844a780a508ea18cc21a88d588563922319c1db0c66) (ReplayFast.packedGroup 6 0xac1e183b901c6012c033806305d20bec10b87a885f7018c0ed864b05cf0a846b3421780ca019c10b88911b9202043b242178bd2076c150842f077e37fc10b8db083a300ac0048e231a6207440718dd700963564033806300ca38246be8db70bea085e04881fd1059074601581db11aa260a074c0611015029637183190e1900ae00085d900564b7c01580010bb2486400081d1001600242ec802b042e013405280810c290296004800103b2077c0528d371a32278c69280e90eea11c48f680bf053a0af468b823b807a175c90e41d1801200042ec802b042e012c0e8803f0f6a03a20e8c001005617640e8421787860ee41758d1d1bf227040a5804b007e074638f860c8297018471481db00c601946b78acb1b56123c16c877b15ce2d5c3e780830852050c4ea402b805617e42fd80010cf219fc00481d1029603a468e414b8aa215242ab806500fe14242cc852e8057000433c867f001200ac0a581d1929e074470e8e291bf238646b780610856202a0e8c94f07860ee4175804b03ba0ec40ef80e9267a00fc20388f311ea009a0a5c14b00960f0c1dc80dd04f20bbc134414b87620ee46948d371a4a12042158b8504ee100c648402b800219e433f85d900120f0c1dc802b00ce01ac68e8d291a6e349468782ef0a0210ac16a8c02805700ac68e8e1d1bf238640318501085649ca015c02b01d334a469b8d251a3210ac3df402b8102184a004c001005603a4004867f11d90026000802b001217ec9244009800200ac6a080e903a2002441482d3029507462188dfe829703a44768001047603a44148009029610c46ff83c307720bac18b8217129e01a40e8421783b2076c6ba848f15ce29d41088bb483a337fc6e78e4f0f8236c2074c0e90062199a0a5c02f006207640ef88371bd611c417340e980aa08ec00081d903be03a410b814b08e2037c05f829d057a01dc38c9221169a22b46ba8f771c9d052e10b80e900aa002411d802b00021c743f2814b00ee1c649108b4d03a20bec2808f771cc9074602a80770e3647440ec81df245e207c2f6829d017e115c9498e4e829700043f2821d013e01540ee81df03b601ac39b802701b601dc38c922103a2052c91784230bda13ac3b341d180aa01dc38c92210e3647440e88e651c82000c2f692930bae48bc213844f09164aaa3f2c27311fd052e0ed848102951d9e0ee83b103b61d9c746928f1b7a187c0bf924d04a222ea3b3c5fb0d7d1c7602a89c1106a253c0348077245e1c6438e867524421d9c4ae87e5084e12047078dbd2616062c4f34835938248bc17d8501106a380a10bc02b0bee085a4e6c01b249527062f685f51c1d03a602a80770e3219d40258009005601c400081db054235044e689c101d12736000802b1a82076c150805500ee1c6433a80090bb219fc4e692df158e4cf48be49cd80aa01dc38c867500962706035895d9bba278c6e44009801210c470c423b84763864218823b0011239e2f68b48912b1a240ce928b0edd207e38d871923da4884212859f0bda48746fb423b800200ac40f889511ce00a40ed823b0542374c8f58ddc847717ec11d48e78bf608ec47648958056207c2fd8217842e000240fc81f000200ac6a0800b1bfe10c40148e0f129e17b45a48d6a903f0004015881f0f6a350412180290016253c41a8d790f7e360a41ac053048601dc38c86752442407c3f247b58016012c2ec87b4903f002c02585d911da1ed633f8471047616c4059865480af175c02b46898bae4802015c02b087a2734015c02b1381135603880ec8707042c115402b8056076c1c1803112b90e0e26a809f23a20e0c333c1db12b9135638d86668707074402a85e900ee48bc38c92892442206c213857d0bd2172c4db8419089e4aaa173c2bd017d052e1508ddc8057012c026881f00d60b9c5a8814b1a9200ac03b9289103613520a5c04b103e01ac1738b51070620dc2f5804b009a01dc38c92890cea206c935814b05a6498c70c414b809601342f580770e3219d412692210e3601a4060807103a236f491784270afa13c40a580ef09261ed47274383809601347118d591c1239dc0158bc285cf2d44025804d103e01ac03480010c42239c34482e7106a2eb406b8382906b17a4060802b00ee48bc38d8719251219d4910881b106a369c941926a906b17a4213857d09260004310865d03a24a3c278883524d64c2c165814b07061ed472b4835a4c637fa173cd591c1236dc01585f5100a01dc73e871905ce0e0a344c81f11ce225400086210d120e0c025881f00d201ac0268bad005620d45a88e091b6e201473e48358bca10f403b87192512488440d92631776369c6da88351b852eee9478e56975b35646a18d491ac610f440248e7800219ec4734b838b961062403c5f5100d2d4621e89cc969b35a47bb8df69693123c9174acb8bde278c12582d91add13567048e0f09aa37fa563cbbb1bf123fe02388fe9497011407348d591aa397a4d6c06311f923fe2f082bd047923f606e804a91f7123c7bf48f785b2123c5f68ae691b7002c01f804a870717f433842e785960b9a000c0011c990b9e33a824a8003076c1738001086234d2000c00100c6019c0328d811c1a17d46dd83831cc6383446d80e31ab9236e6ed81fd012220b471348bda31e4872458c431084900061c18e63000234d40ed8e4d0862))) (q (q (ReplayFast.packedGroup 6 0x37d4619430d847e005c2d5830c846b04246254089872a08d404482829b6f0fa46db426384c60dca732c3cd0ac6430a731c26512a601b40e34e5f83a6075452340bd8aee047405e4e5b8afe12a42458caa956f041c55b4e53a4ba2d0a05ec0bd03e5393e5eb875b0f4239363598bec9c930a3c1e587269c8b0f5492e4bed85fe0dec5f64e418b6613f2301c6730c0538ee5c69331026938e62b88cb29c670f841e34e2981fa157268ac60b1a29389e1e68db51b7938761bd83589a0b1a646824ac78a2a2b1a3a9c2ff0ea5368654d8a0b1b42041c8048e1d1f61388e619837d18c1387693d86a89c3309441fc91c29c1f12e434a4e0d8de60c2c1e343bf87c20efa704d32919712ade0858ab69c0716a433b4db5821a36d26ffc3d31bcd37e618383709bef19d44054d4d8a1635326fac381141537ce34586c09bd71a5c1914de98ae21bea6f3c3f325ed37760868699063d0c7634b831c82e30fec0b84ddb8d164c9c3604dd780c242bc4054dd585d60e3c1de871c9ac7358c3a74dd3871610226e7c2c11b8717846e14dcd860e0f1a6e4c2c3008e371e2ee823e9b87010c11f431d84460c726dec3cd0ac604340f44dbb808204ba484c3e9121136de0a7858106b24b340ff4db5a3920c7a6d8c2c7058636ae023901c99071acc6414da797ae4b5c0f54da19626282c0a08c609b3f0f745d64d9b801604c25dac2351769365e2c383f103fd364e1ee86a30ae21b6a43ac3f110e9337e66f8c609b1f35f40218338870b0fe41c24d8b9b16147428d8cd29b1728bc28b8a168e6b47b439a4d838bba176c19f4d8184ba4bf403482ec9afb0ce4690823c9af309541764d758dea4b520b6c16d02d2009a6b7cd6b00da0ba24dbc6f3136d35ae17782e90bfe4b926b4c4af09cd359e25b855c95cf1a8c5734d658eb6358e3a481aa9ac3348492a83389a430ce42f1833c8a2316042888d209abf210c3814d5d808204c26acc5750c8e1b6a5ddc123177535562b18d549aaf116c40f4d558212146c26841718b1a05c41074d538d6a12a4287814f09ed353e30086c09a9b04ec0d54d4b8b0632aa6a4c6b51a8b12a431fc5810c7d1d8e3b181b09a83158c6a04d43971a0ccc9894d41821207a2194c3bd06520b0a192c6f107b20c94161854906621b6a69fc5fd0a1134de08493169a6b16d42dd866c9a630f64350864d0df134a63248680835f06bc3ad4d258d72051475e4d21895218fa641c6b119053476180836c835f1d240d7434f869e0b7268cd05d1eca0b648344d1780ca05d268ac6090b85344e1de82c09a2317e43604d0f8e0619946554d0d80ca05ea66fc37f1415331e17782e90bfe300e03392e497f714448d14bed82820d624a7c573129d2f5e2c3920e97ab1abc32e870297a308bc0ab4bc38bee170a5ddc235067d2ed60918338975b191c37e4b578a86140a5aac1bd04152d461108a4c84d7057c1354b4d83ba0c0c8ce4b49822e04a40134ae787b6497a565c621058519be2d3866e958f05140d549798226009a4bbc97712f2170a526c303004d0b6e3be83ed05b5279e2278caa938323fc1a049b7860a0f1a4d7c5ab0b4e1b12410c8210ed926b61e391b5052a170a192c3d90649260e00e817a92bb463c115495380ce09924a8c29107b200048d082c0864b0b0c19283c6929f04b40fc471f8ae61c7a3e0c3db0f8124260a7858103fd136618084d891fb0f6c8bf48f3845e0a2a476c2910585236e334866b0b85235601c8e8885f710bc17d473f80a61cfa45dc03d233122c62f489b6905f017441740af801a02ba178c0551161020e04182f09167035c98f4073805a01ca41bc3cd198d20d61ec8cde905300d485141d780764a5a02cc059253903d60eb80f483d70f3c0f5481f807a4a4a405c06122f91b8e01d86e28427019410947c787be1f1a3e0c57317a11ed627f902280bf017c94747a987ee469a195c48f0bda0b5479a41f587aa07d210bc32b042d1d9e1eb923481e709fc079476587ee4c820f5c56503d51cde2c585270b2d1c7e8bf81f7012a04aa38ec25124d11c362b4849d0b251a3e1298285050619e403182ec8ccf02dc3d8412181720482325cd571aaa157231fd20b03fd14062c0814303fd11461fc84508917113c2b0853e89070ef41d6822f0585108e2bb81f6877f193c37e43178cba1a0a17dc0310b9617a417d80790e361c648e892210836143c46f42fb8bd200c42e5851b0a2a435c20d42e7808a07bc92788b2842f03e4347410380a649aa015c06501ee06cc0bd400980d2036a000c009000200ac6968103085a3492081c0010205077e0fe8ac882970e5c1414001935a00ac00083c303b20ee40ed81df05ce019c040807f05d2125c6a0821702964cf44d78a4d04222b22173c04b01c60b9c72284331c810b9e216842b1cb5085e6e7842d1ba9077e46d802b03b6085c02580e30542359c6e9848303bd085e1e185510772155c0ed806700ca020403f82e90a062d5480d8dab1b4e0b446b2414b8772019c1e1806305d237e44e0814a814b175c01e80a483a302ec328410380122422015c00903b6074408181d103b6236c015821705f60a846e981df090623f46b341df83ba077c4a88953004d085e0e8802b00c6076c10b8d79086a0b9a10bc1d100560ee403383c300c60ba40ed821705f710bc21a8e40842f020431f402b83a2) (ReplayFast.packedGroup 6 0xa2468889550c1217dc17585090f7a38fc70a8e311b8a3a3c1a482d317e91ef61dd83c106da1ef46c68daf24ea36a26d7c34b18d936b63588bee8f7b0f141dd82eb07820db470b8dfd1b5e38f41a9c35309ea1ef26c6c6d51a4610c471a495584360f041dd836d01d20a242ee8d110dea1bcc2e1854f0aaa14241e083bb06da25546c68dad1b7f34f42188e589b5b24ac1a583531b5d363668d84311c0124ae358892a92ab153c2aa850907820eec1b6892512aa1ae471f8e1506923712697cd8d1a5e10c47234d8d885a10ec6934d118de634423dec2d317dd109650584219626084454d40e9884203a413884248c3b10d42178e42885310bc21c8e46884b10bc21a8e1b1c86038470090dd1aed1086074827b04e209fc71b8e0b1c4a01842fa842508420d141a58e7f0c3a17f473c89e30ef61f3c36184eb0852120424792bc8c3b1bcc30e86c888430ecc1dd86f10842382c2fa806107760f041b787bd0bfa39e43198e248f7b1bcc35f861d9c9613fc2168e6c884b09fc1388e0b04f638dc1dd83c106da36e41a483b307761bc4210c40118c903a6210827f01d219d413d8e3704e2382c71284251b724884030880b261623fc4f182cb068a363427592a11cf1109637a805d219e0d244f185e5048e4ab473c442181d2488433a827b04e20eec1e08421084a0db430e87bd1b5e36b46e2834b261536b6030880b11fe278c16584eb254236fa3dec5eb0dea017486792910496278c71e8e3f05964ac230ec42504e2153c1dd92551b9510962f480e90cea1ef4212824d1b1a488433a824d068a18726c6c34501d2488413d8d8d1c7e364635c88fe9b1b03a433a922104f60ecc1dd807d0802379447f84eb0056368c0cc8dac884b1ef4138827b01d210849108427084a13ac6c892bb1b1936469498e111ada12040708e049b1b09c413d92968f7b0184138827b0086086c3de805b1ada0ecc1dd84011b220a8449a80d102d91ef602d8d6d0f7a0ecc1dd84011b2236346d6c08b1401363603281810332363401591e3126a03440b74d9180c2372a3dec0611bf91b960308e048d5f178434344218cea37ec70b84211b5a1b6471886ef1c4213fc91e86c281d309ec13f86f10f7a03a47128e170dca38b42f186d91c621bbc7108e1b0f36172c25e841b09b600ec6c840e9902a09ec138827f07760f0494e8e371c16018407486af256a20141a5807d06de39b46dc877b03761f3c47f84eb0056367471b83b3077610046ec819913e103a613f827104f6205494e8e0b0bea018473f92b904961dec3e788ff09d603a495dc5fd257503a67058e7901d21efc95ecd7f01c2398295dc6f30d7d4ae613f8e7f04e2382c37a82cb05a639e4958c5fd0ced4ab61658676a5571b6472c529d8bd21bac9318e34a52f37f436c8e14a527488433a87211eee3842947ce4b086234ca428c5cb0b92395224dc45b0b9e214424d518f8bea01648c7823aa51b0f5c37d528b854e4872941c42f08723cfa93fc2a724e72f2c11d526b97964872934c3d503e1499e2fb85ff050d292e0208a4a9abf161c1f7877d0cca1d7c6af525f8212358c6a0525584160a82927c58b07ee082a925c141241e0dec6b252498062173c20d422d80721754116476b854e1daa6d5c3311b55491e01885e9251a498a274c065008213a291ec345261548e60308360a46b00bc03b523180a601da47fc5f5248d203e13f88fe86bf118401b835f0f850cae407832aa45f10b48905227821a297290fc00322623f7e18c8fdea433448c2188eeea41710b47705201885a3baa8f8c431218939ae1ea8e6aa397154c2a284dea39328844e480a1131d470e2b784de9b37005c6cd50f986020e2487c51a387ae2eb28d0c0c90eb9354e1f882028b0316046a942fb80aa0bea057c1d9015d3d5e1f48f5697770e545dd47378ace1cda707c3d324b90c2e1858e0ea33f0f0c000862d07620b1a8cec02f00050c6e2b5831a94630fac518432d87e20cb2859c13b21650836034820c97d70fac5f54e0d83ba38328c8d191017d46667b88f851f360b4c7c44f719ee63dc48705191803a04c28c2c3cf179145f600a800b017d0576089815ca22b0ffc1e350f7a15e435e77b842f1e1d435607d8130a14f086c85350c38af21b6a860c3d12499253e1ed894e823712cc08d50b78c92364a410cb4922fd17be16985ee8c5f208431750af887a10c48a450a7843e0b0a851c43d085e3bda0aec4b702b928465088f8124fd141e2ef85070cb117be2f787aaa0d31ad48215061821206aa546c6b315190ca61ec83289f3b15d42394b4f8b562d3a197c32f1f39407e10d901e816b02d4013411b8606046a82ec5af0b7a1962067c5e1019d0576181815c84cf169c1334f9d8662139a26bc4d71f3926b61ec89aca0471fb42655021817e03aa80fc21d0505407605f80eea0370ed41d5834092f301044bc808c9f8f0c0c08980fe9eff177466c4a4da36a29341e34f7585aa0b448304f7385aa0b4487b4f7185b244527b2c5b30b4e1a926a3c22f1a8d108e05c84229eb7150c07f4983802a260a7abc581029e080a79ac5bf0b5a1aaa746c08b01d93a26163804925353a0e5718211138d3a062b8846b0df5389e34c8e269cfb14540a18d650a0139de17f8e489ce7178c3534d059a0a315244ac03111291dae03c876b243939ae2b981f69beb)) (q (ReplayFast.packedGroup 6 0xd14051903503c6478c7f6436b88ba1f9a081c5cf02050d4e27784ed202d0d2e27a8ad4865f17449454247807a106a107c56b2519077e2f5834a83530714046405f80a6484a019c03300be1bc45c74103806e2fd2016c055005a067403c40e980864a1a019c05f006603a42ee8cd91b7e040c3658d3b0e861b546914103806603a40d4805f0bba03cc66c81031b7d06a60d484370862390a0d4cd2b0856349a081c4310e023942079c5f7216103a60748033251d03a6019843d085e349a019c05f0066010c6e380e901c606a2074c61d020500ce019807f03be1874123806500ce018c00d805f0dea1bcc2a785470aaa086c08180f30bba0a742e1820f065e03a2107c5a719b2486a074c5a70c3a0eec1e282e90a9e083c1e0855506da0dac2158e4b1b66386c66c85f70a1203a21a6c48f1825077e1dd803300c6153c032820f00ce017c1a6842f1b660eec1e282e91c0235dc70d81df1ba10d36019806300ce019402f80e3078a006c1d9834d1b7203cc23d82c6869b0eec2a7820f0dea1bcc2aa821b069a382c6b68dcb0bba170c2fc85f70a12385447d8e10869b0eec1e282e90dea1bcc2a783c10aaa086c1a68d7f1ae217742e185f90bee0ddc2848d8706a636121a6c3bb078a0ba437a86f3043610040fe834d05a20b647128e2b0bba2f0a200c3bb0a9e083c37a86f30782155410d8dd90bba170c2fc85f706ee142447b8dde869b0eec1e282e900be0eec2a7820f1591077e16881de81d30d346b68d7301d2361a1a6c4011bfa385470884f5069a0b545f7440191ee38f474780e989ea42ca019c04300be0f141d9808d006616b42da823d047e199c20080e3058e03a4214807b1cda10b472540e9811a0eec2da8401236e038407183b307824a1c3d280e9250a100c217854f077646246bb8dd11b6607f444f44038a9e0eec8c48d9d1bb236e46ad8d7f03fa078c520440187660f04123861d01d24a14081ce4b08563982019c559078a017c02180330206007404683b30782086c12387a5038a100496c8d610471100602f8043011a15641e280330206091c0e287a5250e187437a86f307660eec1e0821b013a034c0d48a111a3a363c690829d0b860dac21583b3077610042a3917f1aa237447008d951c6a36cc0f18349150d0dae7308e1f1c0a1b942fb83611ccd040e07180e1013900ce02f8043011a1bd41e285590de60ecc2a783bb0a8e0f042aa821b004e03c4081824701c603840d4897901fe06e40ad8d211ad6170c7318429006639b4710864b1c8e35ec70385f71ee600dc048833d8432375a019c42d1aa235dc7008e1b1b2a00cc137c09104320b446eb4247848e10b42158e5c848f390c2198e468353017c1e283b3047208fc2f082c682074a1c3d280fe81d31e940e2833c80bf017c074810304e634cc13786eb1a45017e081827301d2017c947810304e6017c37a86f3035217942f885ed1cfe39e436082510ced06a6081827304de017c71b80550352178c73d8e4b0d9e1b9c0188e7f1cda091c27584ff11be4acc6dc41a9820609cc137805f1c6e0154379854f0aaa392c01881a91cf61b3c73f824709d6237c3e8872300f220c427f81911b7106a6018810304e609bc71b86f50de61bc473986a5045e0cdc25e8d9d033a01e438d91d12492105c73a84570cb1017e21e85e900aa040c137805f093238d202fc6dd0206017c17d81a91cde0dac0c88dc10db23a4427f824686d710f402a92468353015408186f30de2178c0d4833706d6255438d91d10d4a12f4126436b85f606740c88d991b121ed436c8da28513158425484cd089e15f485241a98de61bc4739405f8dba395402f8181035206740c88e471b2a36cc26d918c80bf10f42f4920311be13ac081843d00be36cc95586f30c020dac364405f89d61bcc02f81051cb1091e37981058c021afa081c105048e040c3a186dd1c25040e0748103048e0a2436e8d3a85131d0c0824103820a1d0c12381030cea205421e87bc849b172c22491f48207091c21e81050de61bc414482470f7a206c944840300a6041412385f310364a2440a922113c61c842f5824d068a040c1658d7710a24a446d9806911fe13ac3308077005a3652428ce510dea4ac472c47bd90a217ac30347438de61bc414445f38de61bc436e82891c590d2e303874324610a261988e72848f041413e80e91a66392c018834b0512382c123877b251248c2123c053048e39fc2f9824d1b2218163e887232461091e37a86f30bfa46ec33b83450596091a1a5c289020a09f40748d331c16014c1a58e24880700c4918434b9cf2278c3bd928900ee00c47254289820a09f4074928e820b04140748288820b363407481050c1217e41a583b30776100c64c434b8daa36fa082c21b0bba04146c687bd01d21bd437985c3069610c4688436fa4ae23fa1a5c6f31c0217d436a8e590d7e1b0427584ff068a34bc98592a711bd04163028d8d0f7a03a469981051a36347c1e283bb078218242fc85f706de34f41758d3906960b4c5f941059a361bcc36a8d3d020a34bc27f86be820b17d403086f30d7e04143604d8d9c6a03a414480e91a4610c46fe83c50776086c2ee8e171b1a18242fb82eb1c7a0b4c6044d8d8dea1bcc2e18d118de2256a302c0e90c0a0a225fac4610831255622492c48f7b0f041dd836d01d20f142a786f10aaa) (q (ReplayFast.packedGroup 6 0x167c201c281081108a636a91508197016c2cf85b50b5a1834215805b0452457c20e80a30b3e09e487785f500c2032c33c863309b908a602d841d0146167c13f883b24fe032a03ed123085644b202dc07d01461074201828104fe13b403085f500b6125c33e863321b5016e03e84ed0bea0184201805b0b6a16b4306867d045218cc8b84229880616b42da860d0cfa13b403e841d054e48e48a68429045113b603e841d0146100c13c827f00b6439c854927f21e908a60708f9a80fb028c20e8403050209e487d90e100c208a43b48675261601f41a2911909da1b8488b44ed8b6a37ca114c0a3083a100c13f90b500b6444c11480e31e751296153823a88530a9c8c7440380b6100c8b684291f32107427690f301c618747a482a90bea1292276d14901461074138911121b217249394403885e028c20e85e908523e3c20184ed21ce09d431744eda2021296168922b00b1100e217841d0146016c8a58403218a0a9c30e442981c2107210ac58b0ab9033e2f684ec80b71074071805a819b24dc208893a80b7016c25080cf019a16ec2da84290cda45ba067c0cd00b6028c20e865d01c2127c067827f04f20bb42528f8f1f123c747bc8f85042a01845d544a58cba123c7b88900819f3e64247895e819b016c217841d0b7616d425080cd0cda4532066c0e11f1e123c4b1405b883a0384252867f0cf61874328842f2506033c8a68f8f218a016c048848f05aa168c39a80cc8ca33d248b78f9900b6024424782d5019a0be439c878e8c5f1bac89144a581461074252862f20fa414c217827f211918be20e80a3094a18bc2dd85ad0ca2195484e80e107c219841608f79218a0a4421790d90b3a09e447a82d121511986051841d01160094009827b04fe08bc0978661085e033a330d1351e923fe40f18199108d18be85a827f0c3912962d685b5094a183430e44a58b7616b432a865107c2088c160829d094a17349418bcb240912961db862d083a00042dd85ad0ca2195484e80e10146022c378829d081a103c2ce862f094a469c2b5855d0b1224fc20f88ab110118be846907d1ed209e48c7905e892f10244a440a38b6a16b430980a3083a125c0679148892f1074009801b0b3e038407180a3006616b42da8497104e18bc046823d047e199c21790f31e9217d47cc8091211a21b441681e31d5606cc7fc40a3814618be27a861da22210bc88040cba21610ac88040a38b6a16b430980130036107404681810b6a167c07180e10c3a10bc94190c520fa3e3c01a8091054a168c3b4876d0cea1cbc39080a321ce1ca4972826903660d1416580cb206518762da801b229243647a48f99054a08548c7876d21e61e3413482cb05e5172686c82a722d9167e2cf913d085e45722cfc4350856452227ac5b50b5a184a26ed1610856453220ec4f50b3e16b42da86130b9213d42cf88d9083a34bc00d80130d9219f433084dd0d224344218805521ce17bc8a644dd89ea10c427a859f0c3a09dc31784dd083a1b24330802f0cfe17248a586cd8ba20a9c5e5822a8c3b13d4017841d0b3e1b24330867d0cfe1724218805521ce452c30e914c89bb0c3c20e84f50b3e1b24330867f0b920c5418984310b5a16fc8a78feb22961aac26e86a7054e29cc8e983e111a51b2627a84290b3d1a462e491f109e919862e484f50c9710c4880462f8b9213d421891228c3b174415388bd13c5172621d84f48b3f10ec85744f58b3e16d42d684f50bfe184c28e86ed10c648041cb894489eb172420e8d2f0036004c27a8ef721ae19fc33e8f111dca3c4c2f6861b0c3a3b5c8688edf05a601843d5461d8b9e180601e82a70c5e4a2a2ffc42d08723be22a3c41f1271107620e85468be7107c4af45c98b6a16b42e490a30c1a3c3a2e4c42d0b9117c64b7850d12d517262d685b51dee10e43068ef88b3f167c216843b08723be42d685b50c1a167c251841c8b3f16d42d685470b3e153c85745c7a0fa10c4764459fa1463c3c2a385598b6a16b42a7c4a30c19151e2a38ef708563c0a2a3c437086244f227ac8d91a5913be1fe918889db0184169869113c51266215843520fd10a62da85ad0c19107621d842d08663bd220bc30107b24b82200c4c908390f162e8876a86bb0d7438343c18b4e16c432a434b8216041c52b42f796c6293c08489b0847301441e040cf8086100c1e28435227a038c0708f3f22023e3c17b90e70696448c20080cf047208f48a585a70552300c3828b4a8697019c7c7907d137e1dcc81987cd22a214140fe834a8803010c033808d1f1e41f41bc840120661f340fe8acd07a61de415c895288031b3436c915085ef010c16887210eee1e3417b914b20961e1a1e2c4030086086c200913d117e105c03180dd011a3cfc83e82a103f603441358b85004e40cc24080f1229a4094873882f2246102c0aa914f0e52172452a83c50f6208e220bc401227a100c9388f8e8807440413890e7080610d489e80e121ba3e3a201c27b080210242cd8c96880317a407180e11e7e440483e8f8f0122100413890e7054207ec4164401a202038c79f80e11f1e23a48a680910bd2010c7c7907d054207ec41690e70bfe019c601808d02c220321e2d101053a44f445885c710310f06017819100f109261ea915880bb1a8c87c4005854a00d43c587890e5a47b433a92050b3e092c124800500ba) (ReplayFast.packedGroup 6 0x4ba0f0c38116bd06561a582f682ff00142f088ce819b003c93c402587121ffa009c0d9264900160bf8935000a004c0f08525127e149c2da85bf0d221afc01286b10de215ac0668e57045246aa051c7ef0fad00960bf86910be22522010c3fd1ffd006e2c684ee8027004c4ac81e1014616d42d680130c1a006c3648499112216442c791aa80370784051817f0036065410a84dd0b1e1bd200dc97f0027078400d84a30146004c01080250b1214b434885f125da1b9480e402589461b3a00dc4a3047e006c009808d0d0a0a0413c86cf0b12009437a86908d9f1b3c2cc46f5814605fc2b581950b3208542c48b8d26064c4a367c56b0d21009605185b5004a006c2df852d0ace166435f86910b161eec0bb86f506e61b3c83c46f58dea05fc1c0890e8deb05fc42d469182fe25322ddc0c11eea3462276c0b70581103e1e78d40881b0fc4280417f82fe07821afc5cf06bd05fe051801b004205fc2b58591081a2e7470780db081203b40e2840f12fd10360bf856b0b5a08fc05185910ad216ec32c868312fd05fe0bf84ed032a103437a869108120e5c38346918d2213b40ca801b00421f8420480db072e103a37ac5b50b5a184c0bf869109da083c0ca80a30036004c1508667011a4bc42938f348ccf199c21b842b086a3be20bfc6f50b1213b40ca817f0e730fcc8eb417f8b6a16fc35f86cf0fc2009400d817f0b6a479401080db047e405c84f8f6f11ee418a37ac5990d2313b43b3862d0de2028c2c78001235513b64bf84a312ce16642c48975083e256a207c23f0036004c20480ed242e1a12206c40d15fa4a942dd85ad0caa1d9c4bf440d83b2028c11f85bb0b5a13b420791ab0b1e4a9420686590d05103e1ea83bb080d08fe2dd85b5047e1a444a6840f03c208fc2b680a309ba0f8c2c4917f26061bea207c1e1047e028c29390551e6a4c4c4a6423f881e34d437a81e1093a08fc4a6440f881e34d437a81e1093a08fc81f88ca881f078437a8d35093a08fc2b485b50b7619dc8ac83d1004a004c097840f0b32162429680a2881f16b42df86a7081d1bd63a186f48e6b0ecc20346f58dea16ec2da87390e6a1bd42dd85ad0026008405f86591a6a16d42d680ef0812032c343474383c2128c69a4739973a19da39ac6f50b7616d41eb91590ced1cbe3fc8bfa8deb078405185b50b7e1cbc37a82150a4a149c49f86bf019a24d4358894d1cae3964114856b23551bd6397889f0dea1d2c3ab887501821cd237ac1e11a6a1bd4976894c8e6b078469a84a3002600844a692ed20411cbe0f085bb0b6a14d433b472d81b603b2066c0cd12691ca61e8925c8d23092433b44ef81b213ba206c40d0d211c1e44588a70422219a37ac87d11a607ac49b46e5a626136c5c646d98a4a0ae436146cf8d6624aa364cdd9085e3742348c57724b5126624c907b085e421a336c3cd24bd199e782842f087a3bd2273cd4102121d8a207c40f0ade139a330c107035513b6989869713a219242d685bf171a092408091d7081239141f283f306f2350c975800511ae23e4492891311420f2c14782ff03aa4a020f0c94503c2221c2d685bf12fa2e34989840925d613b2328c5630c5f1a648d2461d87c2192437c461187c23c622f8c4a1047f15d411f45479b7a13d696184cc85b70a3c06482da883b104483d41e18b7e16b42da85bb12ee102427a81e1004a004c20e812f038613b220ec40909ea24742f8893105fe151c20e45f18716231a2cfc57108531924539441d88120de427a891d079a1074214859f063d10a63cc871310c617c427a891d03c21844214883712fa157c53946118be219244be45f188120de42f8890309ea24741e681e103a61074012801311ca0a3c4638397071604bc49882ff07ce4a042cfc40f0d2e1a644be859f12d517c63f0897c8b47192447644f59642231a20ec4f510c604042f88887083a041c48e85a312f917ce758842b1d6517c608085ad0b7e103c2f9896b0ae6139c3e085f08be713b427a84bd0a6117c65c686a683f30f8c0fc44f589ea25122e4c5771715168e20786a30b3f15c4273455985fe0df435a8db68a8f0e5c46344f5a07e231a276c00512ad13962b884e089bb1bc40ec85792355120e2418834842b085444f442990e2383c4a2441d92d60424431423f881a4c7210ac85b042221f20cac56b0de2103420781db0429028e957800512b101f61f48e4e80b70edc8eb40058036004c20e805b00fa10b421c842909ba028c04680e101c61ea40ca907f22063e447a0840904f609d486390e9054a0b4400282f2832b01f42ac84dc814710a403e8195014610220cac42900b610e4216807d083a16b4009907f01c2038c045840922063e447a081b9037e0e4c81a8fed047e065486344dd89ba17cc4b744dd80b6137428e886289bb10a402d8439085a01f420e85b50b5a1d9407080e30116184c83f8f911e82228c28b81fd12d640d40fa81b3110e078c7f6449787ee4892214c94500b610a42b38517127510a62cb82298b12151c49f415588e2195203ec05b02aa10b403e415580b610cc20e84f505021bb491740cb8502184a051c41d0502107400d8155002626fc02d85b50b5a18449428cd90946139428285f080fb10e4219913e80b7016c2cf80a301961074140807d045210a42da85bf0d7e25344a2856b20e110a6051841d00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc2adce4911c50aa64758e77126508862c3801107e60f9441e822112161acc3818665122d088600883f307ca16f42d785c104420aa42ad893310ae083c3b382110d5621e43a18afd0ca9156e3cf883d0b0e1acc3818bed0cca217a154c01107e60aa43cf88bf207e4a6429288c2855316bc2e08933041e1aac112c527253108861128220848f1aac9894225a07e2312110c79f125e393443041a7834e004434b820f07561a5c48d86991bd225a20d3c01111d60fdc1f983f5034e236434b897b069624844548933120e25cc1e581d50b0e0a3c518866512c9069e46c856712f5032e18b870280971acc49940118e6a004410f80190442007c06583d711d20f1c000804b0c5a1bf405f40cb8b5e17040d38247081223ac2ad83d107aa1b1435386530b6e16bc10d82250552037407180cb0c5a0874343886510ba2484083888890bb21747ee42258ca621a446c821b124222344bd81070ace089410888a90f52162c07085988d8b10241cb88c88ab7091c0d3862d0022087c00c8221003e0f1c2a481d90ab6012c05f80e308e5194e0088023037e04ba154c65305560aa485c46539e720a9c79e4247834e101c20483d507a223242d78011004617040a5838b24a21a9c10d82470ca621bc362906b054e4162362c21b10ee1b1476c4877854e3b9c362c19710d1194e7e78fdd1d4a1744153802f24d5091e00c8023043623ac4348921111a1a64083896d044a08444bd88a91ea205ec92742259f5e0a9c7d541a7800246d411281a7029623220d3c3d5111a0f444bd802307aa004409781a7043a086c464828710ee248447588690b7a16bc10e821f0032007c123865320ba19fc33c856905d64bd43964247820e004400f8fdb048e0a9436248778046004409785bd0b5e086c00f8869042221dc44c88d1114e196405f891501423cda43bc21b020e3f34123905c844f036417442258b6e16bc20480cb119200048da83d107aa069c20485bd0b5e0044011808b07164944112887710aa084444c891b0f52229c07086590d0e247a112c5af0b7a086c475822510d2223412381070cb23f32112c5bd0b5e004400f822510d20c6411382a5111a091c32c86c5817e3c9a123c21112f6229c45442278dba3f62112c225044e16bc2e086a70b7a0874123911d21c6446c329905d0bd6115c250910d220e11048e342478b5e1704353821d0022007c152824701ba02fc42e86c510d121767fd8fd321ba3d62362c5b70032008c2e081070216060c43c88830ade35a40bd88850d8a2f3a123c5bd0b5e3d3c7948f4b0ca641742508f47086a091c42e41a7834e23241ea8409111a0f541e8801100460a041cb9251124216bc2e086a71206087410d8869020e3ebc7d68fab1f720a9478f90dd01ba3d52481c86f0d5b3efc36e8fb8834f0f541e885af043a004401185c104362324141828702964944353888d10d224842de85af043a086c35681071f5e3eb47dd80530ca619e42f78fbc8297087410d814a834b0fdc1eb91b48337066474c417d82fa066c0d281a71d3905f60be8eef03323a8a0bec17d032e3f820c7c18f1206062c0cb8fa69207063c75181831d69063e0cd81a5031e3a623b5c1a5034e48022e3c76b0b8d2406045901e91f71ae446948f98d2e0c7a47bc8f7086210dc7f448f79d3e10ac75048f585a61c0a474c1d90de20f8c8da486f91a2213c083886e91cb236c82b82a520cd236e15582a920992366490869912d9235e1d5836c91a70bfc70e48cfa3a6151431544e38d46138a465c2ef0fce0ba2463c3f723ad22fe0a7837d0d6a0fa48cb48bd8a1e3522448c01500162242453c58b1075219e433874a91470ff406c82069143145c44fc4110ac21342443c88718c522462c5826b01aa0822443cc8d110e222e6a18408910f322464683d515fa427494c86e5063522061ea856d059a45fc927885b0f5105fe14891df05d246cc0bf82c090ff162c8d38005041521f62b5859690e335940ff44f589ea07a2436c3dd0df5219e3ab877c90c746843be45478ac604342a345118286144215dc2b505760f1a302c5f50c0a237a20dc0370835216e04a8045000921468c48383875607da123c911020e21fa01cc03923a247b41c18246908f175c37a9237048d0b162c482c4907715a424f8598906b056c0b280b49063176403d482f8c46026422a4005800a462a410c005104120a600289ac904f00145a84819800a2932406c0051d011ffe0028b4882db00140b6426b800a09aa38fc0050e3d1f9e00288ce8c73001431c47d1800a236a0b7c00502dd1f3600291e08f7b00149964637800a18da3dac005265504ae002812a8f63001496c420d800a08323d5c00524a51e3e002924488d700142354139800a04e22e1c0050b85009e00280268f0f110c6ab477984fa3dfa3bbc5b108a91dce02490d08ed710ec2168ec48e871b949574707a65214b2132cf8106e2099237ac02f00a201e2367c005203e3452364c04100ca03dc0bd8ed502691a4603382790f4917c62fd8279180516fe414923722f516d602992348b5b3a0c53641a984ea06a2277ccf90cca306a26ed1871881126607d91ad075645fa1a5c4af0a42137a0f3c10903cd0bde1de83af067102d600280ad016908fe00280b1241908a611490091d8606147d842299f4a3a740c18eae842b001452580270152) (ReplayFast.packedGroup 6 0x83605280ec83df0294769861f202e01448428443014e01b47e0803b0bf601d438d91d10dc6201a053c0a51da601b47e0819d030a41e430f9016814b01b47e085fb1bc61e9c82d80a51e66029c7b780eb1062001c155908508c200ec17a87310ede4a1411690a0814f029479990851bc61e9c82d85d70bf601b47e0902520da427c053908b1062001c23087c3104647bc94284012141029e15280a721090296071908b1bc61e9c82d806d1f8217ec403908508560292036c5fb043a378c6f285ed09d612940368ed30d22019c6018041212a11641fc835301ee06cc1098365004e08348c482970a9615042a683c7013a07bc10a8335242101b6252908b210a00c4221806d202e014426a905b0fd2207483c90a10322174c03a871b23a2106422d845d000e1f9479944d5894a422c036901700a24214221803109aa3dbc81285bfa3d6427a26ad0850bae110c0188077115a1c6c38c829d23a248843c38419000e115c9888f77213d01b66f1806d0ee6416c30f9079210a12948458443043a01542df84d51edd12964088ed30bf6378c41880070c02416c3b9906d00d612947b748118bda1a4484a84e906a5180684285d708f61854003867d213e41b430d8600900f4a1485044d5818213522f6c8070bda03b42f68f6f100e3b4c2fd8831000e41b4252d085086200c4954871b0e3247b491084a51eee416c85e909e8bdb201c76985fb210a378c03590250ee641b484f905b1022422c4188007086201542f684a52446109a408d025213e42140188892900f13a43489095210a10b42828b888f7f09fc39546e78dce4282395c02f20b516d62da905a8b9b405c42d8f6e887f00bc83143638dd6426a0efc6eb20f100be017906c80b30384845402f805e0164769805f8862421202cc02f210a10ac403402f805e3b4c1b18806805f077c2fa8061005e10fc84580591e66217c02f85d1111e0b2c0038619213d10fe01781df0bea01843df909f0b6a17dc38d871923da19d4197824b000e0b2c4084059805e016438c92a9113501662fa867500b2226a0efd09b0b9a225c21f8ed3005e077a21fd09b112e17d41b1908b087e1caa44bd09b087a10d47698807912e422a395d09b0e5610f444b8ed28e573ccc03088991da61cac33a88071137037c7b7472b805e1caa44cc5cd0bea29441b5c67501ba1c847b7436386c63dbc1b580dd1e650dae1b59084912f038c0708f331ede0a948c79084912b14141a98b889127110c8f5488f8b6a49042f346ef8dde41e22dfc5bf112a3ccc42d8fc0899b158c08684cc911b0f8c86148898bb6176437b4885871a1b0a1c1c209040e15041c14883801e002c0bd487b80863d8243cc1dd0f62467a15dc9b3159a0844529417f87f20a44174825d0de20f840bf87b103ba37320bfc3e10de20fe4148919f23f605fa019c0330575138e29184e284430fa411041e78ac6079a3b9c0330ee519460868650880300ec20045ff887617fa43bc05322f521ce01990d0858b1484162486f8ace0d2a02ec3dd00b908b618c822c90d7161c6a947a780661e9a417c887152111be237882e86370f5c18d48698afe28c2196c1d5065920861ed882090cb0dfc89c486186fe2b1a42fc03522e521761f48bec90af0e545da485390a6069242ad159120d214e1f088528ce3149494c44ed8de238ca1efc3df09d9153e2db85af0a9d07462de85af043e086c16081d1214d16ee2dd8d191eda0b4c7b141a78b6e16bc10e821b0116069a1adc35b10f506962de85b70b5e00642e0801f128e25dc3f081a50ad60b5c338890501b622944b085990192162433289710d7e215a429c649214d168e1f085a2909f0ccc1ce484b8cf60bb20d2c1db0de20692424c67d050d1cd629292ae8dfb162c105465391ca3cc446d8f2b054e3cb22adc2a5117508860a788bc83f3146c92f41a78c1a0a1a0bacfc51e460aac7ed414b8af207e2008c5c100220fcc2db86c1034e052c1fa83f707ca087400c802308120e441c981750442223c2c388af10961acc0a0902705a20b4c5444221911e212c35981412051069e0a5801107e62c8445b414b834e00441fa83f307ee0f9400c80230442224c45488991136225c14782ff0796223c0a5817510920dec2ad86b30a761e4418f8101020e2e34435453b90721e743d683570a7623d22adc3f707e6226c1bd82ff07ca16dc2e086c10d6638bc83690290f5a060c7cf42a98e8638ea110c1a700220fd411088cd120e0aa40a588ae85530fcc1fa88f111de0bfc1f2885302820dec154879f22550aa61f983f511e20dec17f83cb0f260c7c0808107171a21ca110c1d500220fd41f983f707ca088415486530ab61bf401183f300320fdc0ba85c10b6e1b041f2873510aa1acc0a090168e6b075417f8e491c9e213a329c6531265156e0a582a900220fd41f983f707ca156c37ec90b0e6a24ba0a5c08b0295156e00883f307ea0fdc1f288b503aa0bfc39a855a8ca723ac73b8920855300441f2858704421d6410083f50b7a16dc10e86770b75088611081d500220fd41f983f707ca194c37e82a90e6b17042db86c10b7a16bc00c801f041e1aac7a8867701b61cd449389290cca032442bc6b11f411cd60ea82ff1c92237436288e08dfb16bc2e089211216083c3558f51122e2464362c66501922852329c91b03aa00441f983e5125e)) (q (ReplayFast.packedGroup 6 0x4345094237820e042c551423394fa27840848c3a82ff09c443d4011802205fa10fc01110f10876008885a843700444484219802220d210ac01110fd0836008888083df004411f40b5802202d2002c0110009077e008882083af004440641d180221ffa0b6c01102d9069e008826a834b004438f416f802218e20aac0110fa1054e008816e829300443e6413980221ef2095c0110c6d040e00887b481eb004409540f380221ec2053c01108d5023e008813880f300442e140278022009a019c0330479018e35b86fa80b307c40f983ab0a82082a025c66505b5010e0e292ae8047162c94a40198cfe2742008c0190022012c01180431295008e00889430ada128c2cc85890b36008c02c82a9129501663e0852c809700644a38011843e086c1ef80108033023c00c805900220f4c4298de70095016600c8943129616dc2e081a500f6162402c893c803f191c2a68f9c8033023c00c88530022007c4a18853002224041c78923072a243417f821b043a022c14383790ad6153c0768595018224f4967889d0122069a00fc8530022250c1ad809103490066047821d043603d400c889d1286018c1ad80a705060a1c1ca892306f2153c48680ed05fe0304967893d0a4a03ca00cc409011e00441e981d110aa0b2c10d821f058603d410e8019003e01e4143867f0e5901e600883d303a2215416580790b7a16dc14080e30cee1a1207ac94b1c1e0042079d2af128d031e06092ce814f023c10e821b00c64c3c1ad40a58ace14b2048c58b00f5023e46488b910a6004203dc56b25fd01e610f821b04da004203ac3dd0d5501b61ed842280c722e4045835a80bf1acc003404b8b6e1704360804b000d016635f80558d62001a029c49d0b31013e1fe84ec808716bc2e0811f262a091a01dc23311d900e634286210d0d00be11b8826805b0da41b283c6800f00b484d9085085e00b484d85e9210a001c769802f23a2093425e82fb212a498c2f48055102a206c910928911be25542758037830214b2017c817210a00b4170909a800f4214016909b0bd2001c40b9262800f4214017800720c6019c01b87a51f8200b484d85cb23a21b8c850803b20f2071420589b50072416a01bc00720c600b484d827503bd00be016909b000e418c84a802f04ea1bba017d06d212a00bc016909b112a26fc377402f805a426c842803f0082010c7998fc120b613142ad4007805e416c842802d2136172c6f0804f000e17848368343213e1884029908b0cf601647b780371e660af40aa40378b961c8403085eb0ef61f3c213877523a248fc244848d05a200dc048841b17060cf441685610a1e12a40a4872480b341b402c8053805a426c2f590850b9622c440a8ccd06d63cca027d085005a426c2f585cb0c0e205c8e881031e6620541b5906c80770d8c016c02d20c61cac01d8053009e3b4c84285dd0086017c84a80751f8201b40e2840b011a184c85080630bee1b8c7b78f7d213d01b60278ed300be42548ec90170076014c016806d20c501d60278ed300be42548ec90170076014c01690630fd201b683c83732485017e02f8fc10fd201b202fc05f0bee427c0278ed300a600ec03a908b01c218547b7906d0cfe3ddc195800680eb017c2fb909f009e3b4c01d802d20c642142408ded0f924744633845b08ba001c4078f3280db41e4029881d0dcd017e02990cc8077014c842803b085a4252029c04f1da600b43df90628077014c0278ed30076416c2ee90850856422c07980e1213e3dbc247802d009e3b4c831907923b2405c1a4837316d9014e01690630e56013c7698281038a00b483190850bba010c8ec8613011a405c2fb806320da10ac84f8f6f21161cec23d8006809f4214218804f20f200b483180530076416c2ee827d20da179c568909e80a700b4831877b251216d43bd92890eea47440169063009e41e484287e904fa3f0437190a11b5621dc799404f805a418c02990850062378401d905b00be013c3ba877b23a24a243e7873f00f242540c0819d03223f0480b80f70ee2428447f8ded0ba615f420c91f5089e158425f872e809f00b48318053210a00c493e802d20c6014c8428031245a00b4831930b068e202c16588030076416c47f8ded009e001c30c909f0bce41b2027c57d00a6421401882191bc2173c924841909521584227804f10021c6c387873f09ed013e227857d202e086c8428de10952104c2b088010e1e13dc0eb8fc1009e0124384808f018e00147b74057895215f42278152809f12b407a848a807710fc016d085007609e47698431005a3f04842803b04e6416c2eb82791da600c413b907920da087402a885f1e66015c38d91d123da207c197823b009e115c003829d21164c442df4057a10a00c495482390b99013e842803b04e6416c2eb906d04f23b4c02a885f1e6600c4197823b000e0a74238931101be427c4738f6e805b421401d82791da609dc83c827320b61a243b79289086200b201dc0a7014a3b4c842806d1f8200ec83680571ede01d43e28723009d01d60528ed300da3f042fd9085250a428421886e280af029c0528ed3210a01b47e0803b1bc601ac812909f0862015403a871b23a21b8c8508057000e0f141af905b1e66011c43940578bb6015c2fd807a80af0294769908500da3f046f1908b088607bc83c805720b608340358e8710e5) (ReplayFast.packedGroup 6 0x189651c8a3d141a18945ce89db1c1e475c4d48a2b07e61f0c6af4625841e1d9c2ef862d07ae1bc432a85b90c4a28844e487e113b60a3c1f787c5131e1cec0e983cf0e961d5c3d682fd00020f1c1fb8a2b0efa26a23e2cf8b25324bac20447c38d6627f2172c29104a60b9470680f28f7f0f8432685db0db500ee1f0864d0075134614883f909a11ef64c28a07021a277a2ffc5ff21ed06960d2883686d70dac41b47178a661c5a3dac7b514fe042c55547b5820e0424621463f87d21ad431f41df8de242743c381de8f630a5c013436b820e0e046b1426b808a46420d2c1071ac505b61e2826b01a206941b580f5075a02c40f7816d25951e9e060872c863b0edc8b441a185860c7436d412d860204b44a78ae7070e068203bd20700ed04d69308df902691e1e06c81f28ef71bc48e2933103be02a40b688a28eeb082401580e48ee7212c4e841f387f64624103854103e51d4e06c8d6f114507ce1e2826b02d207bc40980e5008207ca2dfd33124c22e320efd1c501522e341f1857903b20fec1e281ef01ea077c14dc29b0c6a16fa02ac6c300a909765c691c50152097239fc0f309a9097612e93128e7727240f5898e8e63170c71d472f8d6627fa396c66b1af1098613082ec8e57034c06b80268e4b094485d84508e4710449684721816e135212ec0f50d3e1a6c06b825d02aa0bb238fc3d51cd649640f746e384ee1a12192cb4d064a18b4326800112a226dc07980d711951a4607580ed007e02fa2f1c3d70c3a19242cf82c7058636ac2f183310dc61a4238dc14106fe21c238cc3f323b51c2e04382868cc31984343470987aa02dc1ef8e8924d1129614784a503d51b061f78e768c832744320846302964c4c31a80a707aa476c1f98409238a49641cf81ef0c12096c04082868cc3099c2e7425986e20dcc1de83070612096412b816f0d81172e1c0866086a314641a84481895e172a1a9c69909010aa62ba8352847b06e411e41a187ba0aa2019c5e1006505f60be81a088b30f3422c432b87b24bca0d4c4eb0655019e03381a88deb0fac37a44d587c21352364c3910cb514ee1f7853a836706cc36446f5828a23ea0cac18103291bbe1f086490db51b9e05980ee8dc7390435544a5879e1d4a20ac3dd02061bea1a8c41106a1104e20a84130949156e149829508a9109e1ee86a10df1106e0848c2e870715cc2c6843f016221420a9c58d08360e0c05880a90802054c10443838b1a106c213838302a610042ad46c181e60b1a213c3db025207c211fc58d0de227442bc91c5266211bc11f84268d6f11bc2df455ba3120edc2ad88508d2b458c217914282970904024804702950c361868d6a8cf719ec33b405180a2061446a436986d21832348c3d30c9234a413e82c28d130c241bb44fda37617f427e467b852a2b2a2cec3d30b3a0b0a31dd1d30df215c49934315862a3f7a310c25f0c4118e634c8b3c89cb12bc27246378a824a8a30bc3bd01fe1eaa2d5c5ab0c2d188635e83728c3308bc17b91ae8c0f0a4c04e46019b920b1a2fac1911d3506867688e9b1d86068476445ed8b4e3dea2f5d08d085e41f22f4c8450a09173e34280390ced138e2b884e28b9b317462d841118b1172e1f08543096a1bec27b91d28a07058c2c68502809f0a4402745c383ba359a2e0c2c702ae01243d545bfa56e22322dbc09b08a909ce13985b68b7b08bc8c045b793e20e0461145b5a4de30da2d7c37f16d1169635e86bb139916861f78bea8aef1eac04e455b8a8a02722a7c4b50d29151e00e84b71d09147e0b3802489ef193435544d58c9246ca268c30709d9133e00b800b02690a6e00e80f905350b3e98982cf13a101e6326863d00f113363598c5e898b1acc64244bf85fe0df471344bd8d662dba256c41108c9129638585a489331acc5de448d8d6636b2244c6b318ed120628d84cc88f3113423c445b88b6321a23dc6b3160511c62b682cd22fe011411dc3fb047602548d3446b971a08748e244638af210a2158c62d0676088c158445d8ad2127497a445b8d86017a22cc107070246a21b4c5db0bb2223205ec5c9017215dc05e811106d1016602c9323023a0444200443f8b1a12bc2b981d90412462442881530776168202cc16326424c8c02c83b5075603548bf8f5b03dd109e2c68401041221440548152883712dc0b58117182110660ad816503dd0e0e200838286d307dc1d58401040e21440af8369034d100606a80d1004d09ae1e283fb0ae6081c8c481690a9a07bc135836a878b0354982436b81ea3f221b4c54d04d50d1e06a834686a3042c1a8436581720c421b1c6650e050d7e2c4929480a715a42c4805286b71624178435387ae18ec04743518d320aaa1a4c49f1da90d1e06880f50b910cae1a2832a86871b0c00340a388c6028c265433d8d2e4c4a19ac6990a8d0cae36186b9000d0bee3f584ca85eb162c178c56b0b310b863fa87ea85b7124c2cd42ab899e14cc26842a99b261a8c4e0427386fe0df44ef4271a0de10bc839426d8ad61b6a135c1ef0a3e0272126c11103dd08ee2c5805782da082a018c5f50bae00c442386f50e361c648e891ed0cea488440f823b04564c2c40588df05e215841e5828f05fe0d4402b424782c24c940e380d101aa052211fc1d90932157211ec883137d08e684e90490782274211bc0d905d908ce1198237130e))) (q (q (ReplayFast.packedGroup 6 0xf5c6f38c890d660fac3f08c1d051e394c39ec2ff03aa1cf442e4815960a084454748119022068c0c68eba90233bc40c5902c901b0dec3f24803900627aa403ca7704222baa401caf704222a02400cad7042229623a2c08b23291c5e045838f039a136c0e344f58e2e1d1219dc56306023e0c19d81010d2e13d23ffcbf100fa2f9a3f2c381184d1f4620781eb19d11f3e0a0837f03f11f3620f8c968e2b194438a86608f930c7c34c8b9a8f8b0e740a5828a8e4b0fe4392414b87c615e458d814a852b23cc14a869d0d9d1f0e2c092091ead06863c98727051a068237cd2bf04d20dda12cc3e1232609642a086ee84b30fec9948161071e091c12c83a7a64e4afa182c5410c210bf61da83bd060a232a158c2fd074e0f7415886f88ee71e7c3d08727107e0a34381865d00411cee2bc83e322fe471412680d71166094c3b9424781160e3c123472f8a460722348c6c51955031e06380ec8cc30f346ee465f879a399434c8db48cab0b1c07283bd052621341b6457d9972143e73292c30ca112b603f802683430f840d041138226048c01342cf8af2466c98a82ce894b08e465942c9978a028454d42398952143c19a420d889e199432a406785120b240338239094608342c48f5100f616642b684ad07ee101c1e88a23094a286a256c58900f60a8451184a30b1216642b68f5100f6129459089ba894b28cc2088a331322196c09989ef0d3204347f7420d851208e416484a3094a08341fb8e0f01224bd4203856707a212b451144a5859208e40338289094a0a8451b841f145912b64f78a37139626442328a32894b1f848eb83f3095a287c252899e895b15f48eb83f307ca12b497687e10cbe26044d089a5132a264c4cc81d30aca0f3c2278665051e189443489a30f76265a32fc57d23ae0fcc25687670c6a083c97687e108124a6425181d50a5a1eec053839f05421824342865d0cbe113c24a841f13ae27144f489f901921b043ef84908cbf262451389c313aa27944fb83cf051e21a232ac5610c4b1ac42548bdf0e0515f620492991a861f0a232c6512586437a11cc289059208e42c482d705e228f211cc2890472383c23244ad8afe160c51344a5943a274c36289f488cb28f43f091d707e628d44d48a2b13b6118e36289fc84730a2411c8369918e28f211cc2890592019c11c8a3d0fc21d9c10783c10bbe19542dc86bf0ce628d44d491c91456276c358866501923d4c7d0917d012a036a11cca3d062208e423186e50b36038c15083690bfd118e445831a8513019c1648a0d05122614507809100f622ac2c48a09083e2802144ca03141e024403d8743255e2e34989899b0b12281c2858a0502021a5c0ea828914110ea62518022874715f498d43298ac2113c24a84ac859328ec505825f918e282c51c8a3b0fc2475c20483b70bc628ec50589c70812097c4f583911371097e50591d707e627ec35987e113b2269c2c383e503aa1b0441e87030cca28a20bdc6110a8218740ed86490de234c4194869d0b7a2f441db91891052037c3048686826b2e3499883f91c76498409a80f907460dda033c62508c6097c0338b9d25da383c97c83f31356277451682c913fd019e12f84630c4a05ec3f08a2302f614d43f089ab02f609243f0899100ce1d2c3e2406782f609248ac83f10b0e0ebc204929909460fd43ab820101820ba434880ed001a019a0bdc17b144601ec8eb858907e6015450f42c98d66357a0bdc4090e760ea4232817b0592101c1fb89aa82f71cec1d484650946129420492990cc20a0407680ef22fa025405f80db001e493c0bd84ff0e5e001a232c09108ca01ea252c56d041a1664232c9990b1206a44d243a98e76128c2c383f10752129423289910cbe030410087590e9a1f160f589ca8cbf03ac34880ed22fa0034046446588120e7c94c807b0f761192252c73b08120ea41cf9299094615b43e0930887531cec1f881d508120e443e283a9132227bc4ee89cb094a27fa1d4c40907220fc403d85890d86001c3e487cd0f9e0ea432f47cf8d6227121d4c3cd03d61d2c389875707511f3635889d687530754147877d07520bfc4fb47c98d62262a3e2c40907221cec94c84a30ada16642c486c3000e1f0c3588a368f871904296473b88120e2c1f991d7137512ae34185f71c06184a133c2670c61097e231862504be4bb4507441d892a107212fc4630c4a097c25545598d3a04e212fca03137a283c2b585351336128c242898503d61d2c3a7875710721fbc43a80c10f86277c12f8a090b123b542c98a070a16043434c889f1401097e2c383f10d621564328870313e2281c32e83f90d060bb4177863504be1cea3e1c3dd0df6474c350869d02aa04e434285fb05d91cee1d781d68cc70f6c47e811703ef07bc0fb44ab88c618942558091141d197e4f289e1083e27a2255c4630c4a280c50784851336273c4de898503d61d2c3ab877d14091216251874300f6166c232c5890a59118e5058465147627645058625090a231c4d387c50b3e28bc231898d1b7a1cec3a5448594161f0c232c7e11475104e32f8663090a12ac20984648f8728ec3e189a7118e282a3e1c9c71476276450587c30f8b27ac38289fb0d66357c51447c393b20fb40ea87c313f60df417f86b30b0e1b0441e87590f3e1c0c43a82d906ad1f0e1eb8de713711cee3ab877d1451) (ReplayFast.packedGroup 6 0x86438b86db109a05a61d688d6827b161c14781d3068a32842b28b7d1956199409e87030d6232e40b385230e8904f622786650192161c41e884110861ebc3c287110ebe0b74248886b092a13c41b7413580ee006498a8a9a80ef006440b8077026a231c1eb84092346475c8ac82b9207e0de41f28b651cbe296409e8c0d17e2305c050814b85fe197a09ec28f07962dc417f87ad0f2219845cd4135986604d4711807700320f2c09e8cb31536318434c810d03a60bfc18f87150f2232e4990801b07ca2ff414787ac827b0f2c09a8e2300ee205c6598b131536318434c810d07d6161c17f86b3063e197c3c882c910723284381864709420c5a09acc33003204d40a5801317f904d603b8019102e0b2c0a5816123260fec99483c50a8204d43238bad0dee0eb4993813d0df1052e03b8019102e397c0a585750c8e12845d686f7075a0eac95b8cb316262a6c2c381691972059c5be808b071e1a1c1b886bb0d9d05a62b1850f0ca212a404f87eb08f21eca0a5c0771966328454d869921be04343a787ef027f228464b413d8a521d1209accb319422a6c164857c80ef00642bc83e3171a4714080809f00ee102481f8a7322b20ae41bc862d16ca2d641e58b7105fe1f243c887970f0204f203bcc33003201dc6308e23238a2e3408083e303b21bc41e582ff026a2ff41f5828f2626274434b8217012e0c7c1e387910f320ffc3d687b91966016429b862f197104d600c88170e762df203bc14b003247145c6824d01062df200cc8170032231c03b8ae3026a2efc5db91a300ce04fc32085ad00f904fe03b88170032468c0338135177e231c5718141176e0dec5ee851b027e29b42d6866c827f205c00c91a300ce01dc09a8bbf118e2b8c0a085790986092498989d11c76376c2678baf264e03dc359813923ca409c8148e4105a6411a03bc077102e00648d1806707ae231c09a813f02e215c437d869702d22a044018af71b4e31120b4ce5f00ce0f2c17f83eb02d245643598807051e1eb439e879108b2291a0b4c16908b21e443cc87570e262f5c0f58b2682e304fc8d1806707ae231c0b88a8110062bdc62583cf0f9d05c61f58e5f00ce0f2c1bd82ff02e245643598807051e1eb439e8791148e198459c417182d21f443a5874f0eae1e545eb84590d322ce20b4c07d148d04fe8d18067118e15e42618249262627443208ddb0812471499881010d2e4c9c31684cf24c20de404f80a923ca04fc57b8be702821acc813902905a2036c7af413f87960bfc18f87910f2e1e743c0813d15d61acc42e413d851e0abc359853a80ef205c00c91a300ce231c09a8077102a274431a91c50152468c9898b8d07ae45645f8933118e2231c58286411bb64c9c63f84cf24c2479463c80db0cee03243328fa11eba3e1c7c98411100901de40b8019026a01da053c77d18f101de61383cb234631c44638b0500ce0f5c3f28169151e041c0f5874b0e9e1d5c3ca80770ae229cc37d86350d2e029c18f83a516e231e42c3877d04021e9c5f84077951e07ac3a787ef0f2a1d2c3ab87e5184e0f2c4968c7f03f2389c1a9813f027a0e9429c80770402031463c4169918e19042bc84c304924c4c8e284cf17e24c9c95b80a923ca19dc06d85ba80332f146198a0b00322a6c08381d3026a31840b48817073a075c5fe801b02e1075e35983eb1536041c0e982ff06f60f2c14786c10f5a1e7c3a5879110ca0d643ef8459197204ec65086970b1a082c1d58d5882e3318435983eb05fe0dec3618cb921fa1bd43cf83cb0f260a7c39341698032109409a8cdf073a368207ac133156e3ec200ccb7d102e04d400c91c501522e341ce8cdf2626274411f863502d21b0c8ff8d8b190644da00cc1350296205c00c8b7d07c6108c14491c501522e341ce8cdf2626274434791e301ea376c6308b1302821acc817401996fa47140548b8d026a0e740a5881707fe05c407a80810f8a0a0c035801901d905c65c683e303b21bc414d8e3a82d3029c07a860901021f1209ac739026901de08386990a3635541a8832309ce00f403b413596fa205c0ef83f902e205a421281d90af20f8c0a5825d171a471421181351c7602a414483071aea0e9c35e808e82d3094406c8237078a228c2288169052e009c04380e501da011c4244171902e077c128853d03ca036411b872d08a205c433483af03ae12920f2c81703be282c6198bc50a7a2a6c0838cab0b060f2c58984f50e9607ac0f28ca1013e191c250847689eb0fc427a453d9956160c128825d0f0e2c4c1f883e30af2282c6198df507f232cc085851b10e204ec98989d1256e4c9c09c808f0d1113d63ab883910ea365c060813b0a7a2f5439241df9bea077c27a8425265206aa3efca9b059215940f644f5978a30cc5058bfd15360f2c08381ab26522c4c655804b8096357c3be86cb0eb21d343c98b9303c9077e40b814b03be0f8c8e280a9171a1f7c27a80f48fbf0f8c2118ca11956113c5fe8665162603242c391c5013e32cc2b087cd09221f7c4e887d523051f3624a8c96874f077c58983e319721ac40a18515074e133c27ac25701020a1c30489d10c6a075a1d3cc3301ea4994659852b0d3241041d39042835732e43e68caa834b041c0d584f5034912966198cb9094a2a6a40bcba5102e2c8465f4817974a32fc81f8ba518a628e45f083cb197e)) (q (ReplayFast.packedGroup 6 0x134209ccb7d003204b40a3813f013e04e400c80a7a13a029a09fc067003204b432483e102ae0b1c11883b7052604fc58981a7060a082a09fc019025a19241f082c7051a04e42d0909d03aa161c6558bfd18662a6c63086b30cca0f343db413980ce022c00c909d025a09641c78b130b0e04fc04f81391942071c0808cab17fa30cc54d844f019219941e6856503da1d2c3ee87cd0921051e2b886108273059409c413f80ce0e3c00c812d04b2022c32483e1058e0edc14980e50012195209cc15b01e504b600c83bf197e019c81f8ba4823f022c6e140c78812016e02d85e2814f2a6c6308cb31c46052c6194077a6460574200405da13a006640b801907ba2eb400c805d00ee060405387bb118e2f74571870511162efc53685ad021205041f4851b06fe03162c38870814f01745e2407780ba006403392f11789017602e88c70032222c978806700ee2c84400407780320174978806700ee1eec46383dd0fa21d2c3ab80a70d662f5c062924d07222b5a062c3eb107201744638aeb018e2cc2053c077003201743dd92f100ce1f443a588c70e0a0f74582808917e249341c88b7081131d5c0534077803201744458b2114b1017600c805d194201dc3dd8cb3011231841f586b3018a054c54d83cf02121f7c3a5883900362ff465580c78b060d8a062cc610d6632cc28d856103021b0c65c852b0afe05142548e71018e4c32044c0190f7632cc40b877b1536074c1e781090fbe1d5472d8e0880ef017400c83dd00ce1eec659807702ba4c8499183b50802215c5be407780320f74033807718c21acc6a58ca1023e2a6c2b281d3197212a40448bfd114632ac09d844f0ff24c32044ccb90032019c1ee807718c20fac6a5811f1536074c650820d195501de180932502c20f141c480d1022604d202ec019102e01dc5fe80c500ba10842bc931313a2198c350869d01ae04e40aa826080bb328400c87bb196601dc5fe805d18c22c4c359858707d2019c08f82c919560224381883d0faa04fa044c81718c200640338ca1025a32e40ae865d028e052406980d7004e2df41ee808904aa2eec16f869d020604e446741498032019c3dd881716fa32cc63086b319420e543968c9708223e347cb86e11be63e520a3c48f195504b600c87bb196615842c381d509521604063c7f713ce1eba062c07717fa01746308b130d66328400c8817018a0a245eb87590e9a07ac54d80c716f903162c383e903aa250400c811f15360b242b281eb0e961d443aa875710721f6448481ff10ea1c0c65c814d028e138c6598cab089e0314209848a80ef01746308b1300320f7437882cb07fe05240968421171a47140ec931300ee2742096c6b30259052602e8c611626006403381491966138c3488cb882932c4c02e8c610d660064033811f0b0e0fa46878ca1059220f43ea813f195504b66af8caa80bb32845898019025a2a6c164805d084207ac3a887d919561eec659813f8652325a09ec74b0eae1df4655405d994204b454d8565102e00641f88587060207541ee806700ba0e24659813d17fa0fe4655844f027e32e428f81670c421aec09a92fd0272044c213815502e104fe1fc838906021ac425486250f5e19743fb8d8102e24c34089813b026904f6650812d15360b24033801900ba32cc1c483cf07e20c040ea83dd051e04f465c8167026a04043ef874b0ea21d3c3d687810fde0ac434b813e827b0a3c00c805d19660e2454d83cf05920fc42c3830103aa0f74358813d02023e0c09a8223027647343fd87fd10861e0c3b08703055a0b54435413d953615941e782c90fbe1d2c3a8874f0f5a1e043f782b10d2e469209ac1c70116363a096c0191942047c1448b8d020215e400c8663025a32cc2b08817026a32e40b9931313a2350c350869d0c6a16941318138826b161c0a186b1261a1fdc3f6833d2349032e1f886b10a21031e989869d13a204e439680d301ae07445c64077842e0ada00cc01900ee031c81f8b52818f2f1403bc01900ee031c81f8b64818f30cc03bc0770ae2006498a8817018e231c1eb84092346475c8ac8a73057240fc1bc83e514b22dc431693151cbe2d6435982ff07960a3c36087ad107a1e7c56b8b910efe0d5c2c380a1055e09142f78702818f006403b9315026a388c0638a9b18c2074c17f83cb07d6352c35980cb17fa228c09d877306b1032e3598d4b07d6077a063c135003201dc98a88171cbe2c4c63083e9018e191c2508587019604f45fe40cb8d661b0441e80ca818f04d4589801900ee388c0f28b7d262a328463082ff07d20f2c2b8808b018e18b42c386b30356148c0fc883d0f3e1c0c1ac83570cba04ec12191d303920bb496480d3029107e63a687df02021392063c08b262a2a6c65080a10aca0bfc1f483cb0d66031c2498cab089e11a43e987db0f3a1d5445f83590fbe32e409d81010e5d031e04593150ae2031c65c8523095e4ba407680d303ad031e17f80c683cb006403b9315026a2c4c72f8bfd18c20fa42c386b303bf1b0441e8d0e826b01dc00c8135048e2df209ec5710dee1a0c34f869b02a904d609a8bfd00ee15c400c8817027a2df20ebd17d029213820b8c0d3265d04f61fc808b071e094499982830c16090402380ef0cfa19fc8d891d2826b01dc09a881700320fbc589813d05962df425086470ae20e3c74692e9012a) (q (ReplayFast.packedGroup 6 0x7c2051c44f0ac2104424a80a2806f142c1ee88c7006e019c1c9905515421b6420283e507ea04fc59d8cf51a0232043628c18827f04fc182822116522c8c1218a48860b19cc67684c519b613bc208915a844316140ea822118e608345f9422184421f0c15080c914f2303c121c495048504fe5998ce5199e33e463d8561082212a409f858085df3064362882e8557142c1ee86fb0d2e474c31685890a4a019c2cc849305ae32b465a8ca31932158420892d10fae1fbc6aa82ab05bf2a7408082b085bb0b7457c8c57118e30d20d4cc5705ba2be462983e308e206a461442dd98ae0c1462782dd15060bbc61a821113da1f8455082df188d0c1616e8a8305de30d410889ed0ce2314a177cc3505cb315c62982d70fc20bc46238be90b12357c3588c4e85bb314c61a82d70ada092416e859885bf2fa43628c2885bb311c2c48be9189e1b1438c8c2885b716ac8e042d3904a4872127c233049d0b467f4842f1fe50ade033829984222c52127cf1f1f5e3eac4608fb882e705cc5e48cc105a20a6465e8525141e148465b85891936330c41d84a3194a0adc2b08a9f0212461405081ed0ea2093c657417382e633041688299197a14945078521196e162464d92a5153e084458b85352652300463286b3198620ec2518ca5195e104424a91470cca13f48a14173998633042518299197a162465782d30b31002e006800b02e6036a169ccc105a20a6465e8521196e326c2b4841d19490b4666192af19810b263d591ae858f146c38d42b7856e0a6465e42b79982162494a8cc082a317640a842b18ada23f2157c08b01c6373a121c1d30aca113c121832d055d090e604824318310abe59182431675080633282db04010ab631c8afa853f2e7c34c8b6685371a9c3228db0853332bc20f8c9a852b1a4c33586be851b09446ea4289a15644520a4c14917fd098e1d5820a81cf1bc439840c5818a039a130c39f081109762fd837284b31ac4546409387ee024a12ad31304a74c9c942424f8fb20ca20d2c3810349091e3de841b048b041c0858a968487113c1d187d30e4508fe327873281cf108c1d585c90172039a0b0c16115d9085e00e8216846f058c0e442358ae2137a111cca7083e32c210bc39502260caa103ccc701c9013e0c7804e8403161443141df81ae077a0a5c395029507e62b18d3683e315fc8e64173816605ca0eec1dd09a100c6218803083cf07742a340638de6018a0f2c0e1198d04de8be80da81ef073407b8136834304dc0ee922882db0e3c98c415f85fe0df438a4159813a05b406b80b525f6009a009c8a302be056400980d907fa021404581a0815b26bc66c405580aa1b0c02f89f8813b0a5c0698453015a0272095c56f2386472c095847283bf0204129806e825712c409541db88aa38a20e8c1870be906ae67a810915650156275805483431ec46b5419385320bba0bdc6b316e505ce14883d90fe105c60e881f0829f053c834416d81da03ac03f80b482cf021425641618cca2cca0aec095004d055e33b85f70d0d0536075917901dd052e04587f2820b041468e4119829e18fa073c16d068e04641038d0d01cd05263328cac828f1ac4266413fa0461fda091c6c3091a001a03bc077024601dc0b18085039104b63548045808a0104072410381da039425080be81eb0bfc1f38e4908f9031e1f6929e818b0d1c1c1405787f6015a053cf15085e3bf2044c019198101761d6824e80b701a48fc8008809f3edc7d181931d3500ee0068858803300641df804f0032383c5be80190076013c0bd8cbe809f00ec00c83e10de2013c02d829121820fd4192405b8076013c00c8b21018e2e92027c0190076013c65f8d310522192426a861d0c221a742a281550c561a0434181030bf6037c176404f814e060401d87bb00ba109465f8a9b009e027c02d8b12809f013c650405b97fa32cc655886703cd013e01d8019216e192405381810a62362c847907d08c23cba01dc04f00322e7401d404f803200ec84e80a70302013c096859f118e016c5f38c271502312c57b880307de0dfc28d81090282031202dc0190c3a167c05381811bb6427409988c7101a03d409f80a70032167c463909d156e10a402d855f160a205441b80890e9504fe0538019213a167c55b8a8f00b71acc02d8fe6825b314c0278019007642740538e0f025904f60038fb70dae3ee2096cac119122d0c108807c81eb2bac40387fe809f006401d83f307c2101a01dc019025a029c0c08cbf0e4204fc6fa839d01ea13542d18047027e0a441f081db004203641fe804f0cd20ba418682e500761e3a096c12d17fa32fc6198c6100ba2a6c1e681d30032192417f83e7014e0dec3598cab0b061994381883d0f2606843308e3881eb1844212857101e904e62ad855c825b006465f8649014e06046fa812d17fa30cc6508b13213a2a6c65581d3079a041c2b283ef0b06199409c81ed013e4ca40ab8cb904461ac41068703196620f42b887931bd61bba09cc6650b060fbc3a588390e061ac4704412d814e06040fd8bfd1866328402e8a9b084a0f340838565027a07a207ac181026603d47d882351501029e00c83bf003204b41f08067014e4bc481f831d080d029e00c812d00ce029c5be86490b7a022c1ca82950905029e00c812d028e006409c812d027e135404f80a6827f004406b873f043e) (ReplayFast.packedGroup 6 0x93c19481e9000e174412c810700e506be0d788f70456093e0c18197050e3ae475682a71d5108ae47b865b064607a416583a700e708ac3b6876f0f1a4a2417c900700e63b020f4c003086e3afa0d7c2a104660e920bac0ef0362034c05f80470a6a49ec033870b16ea0f0c333865705420ca40ba8fc31ea2196c11986ac82eb402c803927f200905561fa8409080e0ebc1b881ff03624b2402a83ad173a476c29a807104f60a04043827501ba1cac0aa8f5102f24b2a0aac3f5080e0ebc175859b0a16019c1d6840906f220ac8eb82cb0cb614b4603813b15e20c2c0f4905102ea05542e2824f05a6041c08482a5035e2bd2169c35906c6042c54242a5820e04241088af4850f0674083821115b9093e14382f9049e1e2c8f682d2850f3f5c21a8fd8849f0be415287891bee3c820bad0510cae0c145f28175054a0a9c79341e98542093a0d8c2e904ea03b20a2c143028a2bfa08cc2d70ccd01561fa91db105604cc7a88407075e0eb420491d70a6a0dc40ff86c3023237c402a82d703620b740aa860b0d0e190c03381e90706001a0f4c6c305420d6412c82110d662bba0d8c3c305b904661fa91db105604cc26d929880ab0fd48ed882b0266159c02a82d70b3101561b883f503fe476c41581330ace101c1d784090a960154174827501da163c26f40558a960fd48ed882b0266159c26f83f523b620ac0998f51080e0ebc060857b075a0dc43618df103fe04041e4840906f2475c29a850b0b1e04640998f51020207a45a381b100aa492c64641e994922af480c882e83632d1c1088a3c82331b0c1bc83c316ea055430586870bc2190c143806700e20464150835904b2084423d86b5083e2bfa08cc6c3000e06c412c87470e9a07a42998565165633bc08c8c7487871b8c17543bf8d322aea1d2c3a506510e9e083810b15750e9647b8fb509363eca1d1c13302f90e1e34c8d0686e30dc41c2c409071600645d34371870a10241bc838b071a14d41fa91d705ae0dc21c1c6b118a10dc64dd8adb16ce09241f88a5d0422041c73e8ba31daa196c099829f1f7d0dbe2b58018819b0334046430b8a9e0c2c0bb42478de2330a122c247048a29ea182c2dd020e0c121afc35f1ff210b47f6435f88720d7a1b5cf49085e3cfa1b1c6b315150d7e2178fea86b30d648b3842b22ad0d6621a842f228d0d5e2c884fa86a71d042cb4351a24210c477643479fd2061c81840638df6474c03184f6867b15941b54339870e105a196cb5b0cca2e5a15bc2b715390c7615d831c865740ac0c18fe28653404c76681851f750c9680a81851f790c8e19190590ba6413a191c5d70baa420a18ec6c3000e0a6635884bc833f0a6454e418987420ce2027c18f009e06240c2819f201d062676481891d4d07c624f81f08637100485f40c781921d740634139878604e211cca9319260a8464a823918550c362a292e6860f15a441d854d08e90aae5858bf9193e32743628c5a83e307c416b8225027e019c0f881fb05420aac0b942fb80fe021407180e10aee059a177c3a305f50aae2b587bb07ba086c8e986970c5a48ec6568cb51976145c25480a283e304fc03392f1197d04fe16d81f1027e084416b8a9d19761f042b685890b2e00dc0b941f1827e08440f88ac1157a16241788ac483e3084409f81f116422e84108813f03e22c8415585790ada342a155d307174907c654e8cbf06be32ea09fc1430422089417782ab05b60c1c6618a9d26261a5c09f81f0860f0b6c17783d10e0a2c848ac882f2532296c2b6803719fe1b1461042ef8f822a741e8870522b22acc41786c514f10aae65a83d10e0a45641778cf4844b2f64679822504c233c2112ccf3044a33c4290856b05550896651822500ce33c4183813b249e2ca40a18ced0b1233cc2b5820f14e6177c186852106361aac240868b0a110c366788ca3060e04ec1128067249e2ca40a18ced04c233ca183c2dd044a019c678830716520fc4679830d155a041c1e682111b2e1d643a68d4119d63d446768317870239f2186cca319e23e2c1079299213a136c18d43079946231c67942e185c22fea112cca3044a0c1c16e422599e2328c3388ca3044a31cc5508cf2844b33b41128b291c8a2ab40af830d19d5089667888bf0f461fec2c0822519d50c3639b8cf0860f33c41838cf30ad600dc94c430799e20b5c76a8bd880db41540368066860b0b740858ab885b7006468542618ad64b1a11bc5890a4a21f210dc56b10d9029e053843d0862454a0e6c43b1df9058e0b1920b1dc9058e21d864a80ef1494994853504364c8c0b180770a0603442f484b7004e059c11b81cd00920e6c38582db0a09047610d858b0ada093408e840110a10836358848883ff20ac13040e782a615b42c586f1209238ec07391c50d6e079a0ceca6f14da067451f858b00f629c20ceca63033a29ba0d7c58707e206bc0ff419d833a29ac53883d70fc2101c52f8a6707e61b14530419d94da3d440ce8a7114be29a48d18a650b0e29b41f681d514ce01ec106858914d506761fa91d714e1066e114819d03363a9a0cec19d1f4a3e8a134c81120e900be1ec83c7103200bc059826885bf3d949424269875a344a121c07f011609a2110c443093500de28583dd0df61a5c8e9862d055600dc6568cb5194632ec25480a3193107c62b087eb262e07e416f413f8fea))))) (q (q (q (ReplayFast.packedGroup 6 0x57c4ce805f03ea06a4115808f15e61eec58e840f15be4bb4591408f82be267402f81a9045620dc2b28ae51631017e047805f03a2231c57981f500be0744463815f133a083c34b874f0fde06a411587bb163a07e458f8589118e01ec59141d180be07443a5875702be1c141138bd700ce468c50c41d180be023c3a5875702be27845eb8739044d04060d4822b164a335c0a0906080bf017c080808f0e961d5c6208b250e0a08ca02fc1f50b1607442cc859b0ace07d4927815f0a5a4ca427f805f044d074616b81f48203057c50d408f83a2057c50c808f0e9e1d2408081d1118e2c8c3a58757081a336a080c1f502be06a41158a1b19ba14542e5813b0286493c592408f83ea06a411583cd0e9e1e540af808f044e0bfc1be84bf054e09d422c831f1426040429084af23b909d60fa81a9045612fc13a42a7844e057c0d4822b00ce116413ac697041e3d4466b408f83ea16240e8830f02be06a411b827b026620ec03383811f620d9c7dc86d10dba001c7df86bd256e196c1eb856b011d08de7a881f483a307440fa830f02be06a411b827b02661ce432d84dd1f7d08de0e883f323ae07d42b381a904561d3c3a4874b0eae057c50d8107070208dc2c5924f1a9a165a11bcb2502be286c0fa840d054d074611382ff035208ac1e6830f0e9e1e540fa815f06fa12fc0e8827b04ea335a0e8c22703ea1d3c3ca87490e961e740af81a90456159c0e88067020e11644308697041e0d2c66e41d1a346127422e8ed5164a22fc66e415fa5e2057c3b282a103ea149411b8f5105a2196c26e90930dda1ba483b9099072e18520afcce303a2089c16881f5035208ac11082a10e6e336c0af8cd483a30b4c15081d105a230fa169c2d107ee46dc61f42d183ea10241c682d304420b4415042d38e6a07d2168c3f70b162d5495741a985a22bf40d442d18352412464d41a983520a8472281f5075232620d4c2d119220b440d48c9903ea128c5fb856d05a61ac464d8d5f01222c220d4c2d1191e07d464c8c91089e14d458483f10b0e07549528bc1094615b40d48c930ac20b642ca8c950d62189464d80070cba0f8c96992330d090b666478535161206a464984a300ce032c169d30719290b460fa82d70ada476c98383f3044108ce5eb822682170b44085827b0465042e61e8cd30216285a119c2d125de08ca168c2d10d961b747fe42d19ff61b4480142b99ea21ce411041fb83f60a845d892ed05c9080664d8bc125da32620d4c1a903eb006467041a983521d6422b83f103f60a84168807305ae3b54110820103ea302a100c1fb05420f5c15c82010a02019a168c1fb054232642518ed5192a140403382a58a4e4aba100c1fb05420a943be8cca83eb1df466841a988ae07ec150874d03d608ac0fa80190e861f045c693150202019c0d48201089e3d4466541a987e20c5c0d4420180321d0c64c801903f60a841528f510dca080466541f599c20fc40fd82a10f82310464d8f8b03ea040403383811cfa0a9e7a88cdc854b01cc7a88c04851b302c0398c9a850f30e46de8cc484f704047c5823284eb23e410741d18e0a0882027c04f00cd066e114819b031a0742127c2d1086a10ac7f642499622084454c422b95262aa439c822b14862aa455283f10b0e15ac0ea82a10de2089c11086b30b1208dc7a880070b2e261c55184ff09f2142c90781410e36402c6d2855d0ec21304263844d0a7d08ae5548aa501222a9a113cc5918d631b42518c6f118e15ac15093070441064e22a86270325088636180070d6231a2103c3f9051907a61c382dc83cb2d5c91d402f843e00ba0d8c3f50ea501f600c8cc1003201f451d903f174d01f600c807c816f4cc42c6843f0b7e082203eccc100fa0b6c00c8b45191606043948c551c8a2b0c0e983f71c1e2f8c92e8cfd08120ebc05b8c1f0036228c06c82270ea6220c4c18275020502de2c183eb0cca1b0441e913a80fb02240ea801919160fa40a081b118aa0bfc1bd807d04221024561824923b6307c1db858703ca0d543cf87a30d821d7c5f18203016e0f7c38480c104f603920f2c587183e322c0a083e90d66234c3d187a10ebe20fc10182d90e0501f600c8c8b00fa06c600c8b21174d01f603e8c54835f0e0416e419d8746019a0bad089086e3b3a0aacea7086e4032092c6b10989046614592df050501ce1b883f523b62e742048407075a0ebc02a839700e6055408c8115024a1cac6b5917d040d04665ce83f523ae102420383ad00aa01cc0aa81c3255e195c1cb86151056121c0df91db0a6a0dc417381190542194c0ce8bb1179a12fc5dc415588120fd402a839723ae05540de81b9255e185408c8b8e82ab10241fa840700aa0ebc1cb837102aa128c0f286150392046402a852708120e5c1fa83711056476c29a82a1170e2d8452a84bf16d5055620483f500aa166c29381c501da0304292839723ae476c29a837107ea20ac0aa88f7173e489c5b341598cce05565c38acf16d61f0c5c44073893e20ec0ac859b0a9606f40e180fe80ab0fd420383ad0a6a0dc402a81ff259201cc2b4849f10764c1c186854b02f211d407f80b480e70b5c03383f5080e0dc40ff8055075e20ac2048b9d23b6475c29a82cb0362034c0aa80ef017e00a493d804702ea09dc1759311035e3d4403982a11f860ca48058ea704424032039c6c311ee) (ReplayFast.packedGroup 6 0x5c1608bb30292029a00bc62d0002037c237801704121574017c4d7242a37ba00bc62d000202ac237855d09ae485429684bb0d56005c1c483ff005d040e00c82d70009035e071840b0581003e0078017011900ae079872b01d50016002802b01ae14b407ec35b0031001600c836f0b32006497680d7000a00ac0e28409047e022c30a805f06de165407e81bb00fe070404283e10a96185c8f391d301e60b0401b811e81ff32d40cf82290a363eda07ec6c3028e0d6206bc36f07c21bec002823f01fa035c1b787bf00ce006495292ed053a1a8c01584db08be1854306840904f217dc0e881af1fa23f9491c8fd481fb27cc00c40d780324bb4033822500324a94976836f07c21bec2cd87bb09b60b7402f824f03a2041c0398ba9156619cc24a869481ab467c30a81a9010e020416087ab0ab6079c26b852c81a704cc86a8139235d018e00c92ed045e0462002c0050057166c00c4005800a03b2005c64d07c2004417e818924ce35e2002c23f00324bb41b783e1053a1bc406a82cb00e6034c06b821f021e018c00286e7004e002c0ee859501de1b0c02f81b102161efc30686150bca16cc2d885fb042e1aac22a86db020615740a382bd01fa00ac15182f30f161e248f68675045a092c856400b81aa035c069801900e6009c0ee800b073a09cc00dc01b00bd002e06a80d701a6009c031810f047e0dbc378800b03ce14b2005c0d50522006497683e10b5216c431e82c3045e183c085400580c6043c06a80d7043e034c1488013047e0064952836f07c21bc407f81330016209c013800521aa157422a862304da07ec16140ff80c6043c06a80d701a608fc00c92a525da0dbc378811301de02cc08581a10f7e1ddc3064063821e035406b821f00320f8406980730522004c06092a525da0dbc2a5858923a61bec077864d01e60af40ee806309da0b8c09a80ff02aa070c0a5828302b1055642782830639052e0898220826b05e40de8283044d018e1f083b50606018a087c0d5003201cc009823f25da0dbc1f085270a42042c3df860d0c2a17dc70c81790df61eec26d814a81ab08fc00c92ed06de1bc409a85270a42042c3df860d0b620354034805b0b16034410280ef08aa46b407940d5803204d402f823f0a4e019c29092ed01aa231c107815509b623dc0c181970be503561b7810b0f7e006409a92ed0c1a16c411f92a50de2035410f81610b16034410580ef08aa0ed4079810f2595058602f852700ce14840b040d5803204d4976805f047e149c0338521254a03540b0c2b702ab19cc0ba815502c2050c277413586de0f8437d836f040207ac11580db02161efc426800900324bb411f91d7026a08820a5c39d03fd04d6952810b00be18543f9814b1e4a019c15b88f702aa04d40c28ec68147142c11280a3021232d2051c36301462aca0f5c1eb045702ac07742278c2a042a0f5c201003a00ec00c92ed06de213408581eb261240fc30a41eb87fe07ac085801925da089c1158d470c2908ae00c92ed254a04c419c8614845332d40848a9c844f00641b7810b0f7e4bb4110d3270c19007600e801701b5080617a801883ff071c0338273045107ee2a9845501fe0cdc95b41f5816647cc01d41eb86de0f8437d41d7962a050c65d41d185ba041c54e4135885604d20d8c8f700bd06a613f861482bf107c02f413d8302091209ac4371d89040e0818eff086e4512081c42b08623c2a06cc837020e1d8a015d10f086e3ba2010c5af1365006e1a8842b086e3baa009c5350032228c00d813506e2320c361815f00560084009852b047a362c1c886c91a0a45da010c13500420ebc92e402b82be14d409a837105b6383c72283fd01b246242a0854b0036228c01580ed01ca128401082970206220c0de81d6804314d409a837102be006c16d80d901da00840d8867d072e04f2015c535026a0dc400d80d907fa46242a0854b1146004c015852f09c1057e2048134827b017c29785fe826b14d4044410b8cce017a080c5ff00bd0296208805e811f147402fc0a50542017c080822080bf017c64b8589011d040602f8c9b00be029458483f10542325c0d4822b0ad604040858a010b2a3254358813d0a16149c11c8c9307ba0e2418084a91a8a04ec100821b053a0f3c09a8337067504f602f8c970202166a085c05f014a2c242c382a1035208ac0858c9502861ac40658515034a324c3dd8c2a8217017c64b856b260e040602f92e2814b017c64b858b011f326403d8c9b00bf07d402f82a105ae162c047815f0b32029494c408f83ea017c15083f70b1a49540b584970352057c463932925323d4427f8401005213ac415840903fe196c13d813309ba021c0858ea50c3e18147e9405f83ea017c2b3808f05ae4bd202fc08f118e017c0af81a90456286c66b840f1c1e2f4a047c227011e468c0fa820f0ece177c2b5810102be06a4119827b02664c9c154860d093e4c2409e408f83ea089c15c81f503a2089c080808f00be06a411582870aca07ac41b81fa8467089c15c81f4844f074402f81a90456089c41b8565199236f466b8381020e023c0fa828d07da0d2473e8cdc844f040462041d182be28640af80672346286a080c23302be286c047823303ea0744382822717ae1d6c3a492990812142c1bc8100846707d42b5870504420b5c98341d18e0a08dc110408f964a)) (q (ReplayFast.packedGroup 6 0x4964051903700be110c692402d828240bc0398b211a862d72008c36500cd002e8d18a2c800b0f8400c8005093e002c1b786f1006a163c8e986fb0c9a0044293802d00fe021415786ab027212e43d5402d800a006401a836f25da004424f8527006d00461f0836f000a006401a86fb0b1e002c071849f254a1bc400884db1b36018a008c3e1000a0dbc00c80350df6002c24f858f0de20044269813901ae4bb407191d30c7a035403380450206017c952804900320014008849f0f76019c97681ae80231bc41f0836f00324bb4002849f0016038c01a858f0df6474c31e80d5008a040c9528079082a1a742968011005a023404d83790c322dfa046c067011a025c7dc8187202100b600c8005093e0dbc1f0803523a618f42c786f103ce4bb400580e30df60354022919f1bde345c27f8139005a180a046c1e700ce038404680d7052619cc05182bb212e3ee47b5848f0355026e24f858f0a5a079c07180d5254a026c06b8293014604e415d84f90da2001a051c0870102009a04dc05f0c32026a008c019000a127c1b783e1006a474c31e858f0de201e4976800b01c61bec06a804501c2040c02f92a50522004406b91af0042026e15d827080f30f841b7801925da001400580e30df6474c32680e100f20a44160817f0d8e0bb203cc019000a127c033804502064a949768078812f06640c68fa8811b017c195827080f319cc0a4819f060a3ef2024c19f04e101161b783e1000a006401a91d30c7a1bec2c7849f0016038c8cf80e10206017c95292ed0de2004c8d382090ce60edc1fd81bb0582035c03391d901d246bc09680450a4209cc0248149085e449a024c3051fc5011600b898303b500d6002800b01c2038c00c8045009200d42c591a707f61dd201ac00b008a006400283e1093e040c95292ed006a01e4033808d0102017c30a82bb012d02361f080050016011401a80790092084c02080e3011a026c08d82c881370064002849f07c2002c022803500f2019c024821301c2040c02f92a525da36ec259823501460a44059845f013502ce339819f012e48cc13c8373015716ec09140a38032001401a92a500160f84022807901c6127c033810300be4bb416081a90137067c04bc51d0bd501e602080e300fe049c08a85c10f560aba01ac045001601241098019000a0f8424f80e101c6040c02f92ed06de01e42a6860723a61bec04b808b00fe06fc17d8113103a03c407c82af076e0a440a482650ce60db4155822308223d0c8828f9321d6432401a826e812f0f841b78019000a1bec022800b093e038c081805f254a4bb40338133066e47cc339819f02924244216908080c70104069808c808b00641b792c7008a0064002800b07c2040c02f92a525da0dbc8e986fb0b2e152c04b808b013606e403182b505ee18541af8b7914a604345af4063812e002c002801906de165c2a682fb07c21bec2a5809b02b6038c081805f254a4bb416081a900c60d7a04dc07f010a072c30b80d6812f0064002849f00ce0dbc2cb858b008a040c95292ed01fd019603280cc80c71b0c02f8a9d024a001c0f1836b1e8a11147a6404580320dbc190401780ca34348dc817680170dbc00c8005093e002c04b80a3008a040c02f92a525da17fc2e387bf238218543068063023217ec2fb8231002e026c03386a90ed60dcc1399218813704540a4872b05d9005e00b842d0399011604b800b0032001402f849f254a4bb41b783e10136162c8e986fb0c9a028c02285ff015603dc0ce40ab866e046430a40a3839e05f4033409b86de00642cb8097812e002c00c8005093e0dbc1f086f10b1e474c37d862d0c7a0004026855d09ae48546f784bb01f6071c0cd8066812f002c00c8005093e4a941b783e10de2162402485250a42474c37d80670c5a18f400081e7009a0d5c0cd8771026202cc02282c1076e1bf2024c2610031002e1b783e100161bea00bcf1308624532005c1030032001402f92a525da0dbc1f086f10016028c08f810f0d361a8c04d85890b16474c0248291012e0ad433980e503ea007427085ff025e18548e0838f002d01262c5805f093e4a94270804501560454033819f0b8d011602481f5008902ae055858b0aa24a940978027036a017c2ff8615071e077c14440ab80be02ac16087e90bfd047e1b783e10c9a474a087c019000a127c00592ed013616242c5810f264e0ccc02f85ff0b8e18541ca833900ce05e40c7410f80be18342ff40178292051c00b843b1e35013e0e4804e8147152c04dc00b00f321f400c40178ce605240a391748017040c00c8005093e4bb41b783e10de2163c8e9862d0c7a1934000804d09ae485400b86ab25d601e414883310582037c005839516fd013623784550136039200bc36f07c2001400c91d30c5a0004326849f0b1e1a5c081805f254a4bb414e86f10ce6005c1de83b70526156c09c809709ae48542538def01ca4bac10580db109a007402684bb0a4a13e403383770146067c053c3251d9d028e033819f000e028c760843120c9028e1b080a31f59005e1b783e1000a00648e9862d0002193431e849f0b1e040c97686f1002e14940f380a70166037c23782bd01e620242ae921506ae01bc240807906ba096c1938188814f0dbc1f080050032474c31680010c7a163c24f86f10582039419884810b6e157200bc67300be) (ReplayFast.packedGroup 6 0x32ea094d1c5198504861dd80890395045e952807c821f40c4074903881a70f441a0406b80d63b24078907c81a3055c341404b8796012a066c0890215031694d8dc70d0d02f62b58592816f18541c7805f016d02e63098cd904b902de059825d0c1902ce30a805f238102c6247908101d2425a057c4a9021e0bba044c4a300fb022403e40a98ae6076406980e50766023c96e81ee81130e1404440418bee49da00bc1dd002e127c05c8423018a02f42e480ef075602bc0208214802f005c059858b0ada0334869917f016202a40d38262802f02cc05b8e450562045c094815308020c6c00b813101d902de72280b30b1615b405b91c5059a434c42883ab01a20854020817701dd02de059856d016208ec05b80dd01c649b485f81b322fd02de05980b11c8a08ec1cc80130b16019c0e4807b0ce602dc235832d024102de7228067016607842c5807b073202dc36186150532077c0788ef2839302cc72283a91985008e01181c883bf3bac086912481a715cc92c81f6816739140444057878a02cc33180d10a82034c058805683bb39145be41db838a485a0e7c61500be18320c5c18b20f5058e0ed8f0882b3077476e405f8c16017c20485db0bb20064661406b8206056202fc60b05b617642ed87cb00be0b5c0b9405f8bba01ac001805f050200f42ec81c9065e1da433a8162839307248a0416380be09dc140806b0c16073c305806b00be09dc0b181dd81e243920b1c5e702c6076e0789142839f3bd476e81d102c7202c165866e80bf0a04035805f0223073c87f405f82220a0402f41118c1604442c8888905ae330a02fc05f02c507460788edd23fa3c220e7c0f11dc507360788ea08397101c12340198f9600620e4c0f11e0d062e0788ec68223182c16d406d81f63b12035c60b0bb2176c16d87cb092633fc08e8225005b18dc41d402381ae03ec77d4011804600b4251801103021f04296859a804700b42518011030215b4011859b00d6130c20483d5080e0fcc361839f02f214b438f84db0102053c3658007025a05440c5811b206d01ae0168011030212140b9402d805a2cfc7228cba805b004465d802d0e32221a008c01100d63424008806b209215b43e382ce80d701b40e480b1054a072405484a30ada1f1c0e591cf022203b40e681cf171a025c12681c300d60a0a0e7c4a304aa0736628865b1a061a640a741cb81520444251810a8223022c0b38111171a2e8a0e4c4a3238a4ba45d14011802228220dfcb7916f6294c2878b5e83730e3c0a341b59f2203c474b41b1a06a03c475b414f829e3c2c07891448063053c0188002835706dc20c90d2835345340818efc83430efc542419d833a3c440738efa833b03c4081914a8337360c19f8f650c25065e5298b7b16ee2de45a5846516bd06462d985a70782011201ec003233a00f477a4031a0763c2c73490f1006245120a7c14f01f63bfa0a7c11b029d063e0af8cac831331340848a8482ff1c141b7817282fb22ac54a41778946330a0b8c17101f2035c83f4175a25e03a48904171a0f603a4843400b82ea002c033816d234605c451b806700aa468c4ee86c513fe374c4dd417580ce05b48d1817108ba26aa005c067001605b20b8c25f147505b6506806705b605b42c4883a82db0b6c5158a3506d226a403989db08c60fcc8eb8a3c82c73b94078910082c30c4c7fa415981ce3b120aad2f907a60edc300415181ae3c02096d14701e23c32047c099011d049e093812c829f035c785414b8ab2024209cc9af238104b676280e91d9504ae103816d052a1c7207bc0f7194d049e08680f120fd03de0528c9c811f11b422a405f80be0a0408180e71dc1017e047861500be010c03384a101ee33642fc85d90bb618dc095870d1b1503de02f80430c2a023c03384a10da603dc887405f8206017c94285f90da63ba202fc12700be1b7c88341278dbe3b9a090c81104d23b3c0c8901482272cec0898ae116724bb459e411382262c3c5908ad282272c3c59c807315d20a3c2518af507962cf42b591d7041e4c1c59683f3256e4c9c59b86c30cca2c0433b86b91d1621a2021c1c50372048409381c5024204b402188850372493c1c68ba102262b640a78b7281ff03fc84680e720fd010e021812081ff03fc074907c826b03e40749144825b0484096813189462dfa096c1c50b360482093c58903c9048603e838d0111017e223805e823f112402f411d892a017a08dc44300bd0456220805e8227144c02f410f8a1a017a086c43d00bd040e21d805e81ff10e402f40fb886e017a07cc43500bd03de219805e81e310c402f40e9885e017a073c42d00bd035e215805e81ab112c02f40b7a64602da02cc05901cd031e2c280c681a70f6c0b840cd82220472062c121018902ce99281f28093012400c40a38cf2054204dc36f082901ee03d8018812f4abc00c409184360062046c091003101e62b690d30082204a03ac16300bd018e28c805e80930b5c1784045a3a601d437b40378942127c16d40358b120d4a016c3450d8639140c0817902821acc1bf82d7253240bc01680350d8639140bc903d062202a41ea839f0a5a4964051903700be110c75e40359642350c5d1402d82821acc7228181068a05e4361837f205e4a6416b80351642350c01686c5173100d61a286c31c8a06040bc903d062202a41ea839f0a5a))) (q (q (ReplayFast.packedGroup 6 0xdc03b85a70b6601142698018808302241d88040806b079c01780890bf200d40314001811201340e7800103ba038c02680df011217dc2fd806f05da079c0a4404d80020774026400183ce00041b7805a809b038c08040018002023c2d880e3011201340e78126809b000404785b10b5216e401b80e3009a00bc0328067002201140a040658002038c01b804d00ca048409d844d0112124c0f3807500b22c545ff80c7195901d600081e700ca02240a4406581c600dc02682b3011e18a404c80df0112447c0c983ab0083474c661402f8112073a000c065005e00042ab85550112010403a84fb01b2043203ac0df0112073c2fd85f701c60674037861b015201bc03a82ed0156040c7c79199069902ae7498edb091e033a054c2ed01ce03c48cc834d1d2901be0d480e7046101060328089039e169c2d98615005e0104107903f00d70114661404180d602240b68065039e17ec06f80e300de07942d88041005e00042ab855502ee14b426b80a90dee058a035c08902da01940e785fb01be038c03781e5008200042aa8037095e170c0f780f30322058a020c065005e00040448041095e12d40e785a7008a041a020c065005e0004071808900d6010405580d9028502ae032804101be0224055815e8083037c044840900e611fc30a8041024609dc2dd40ab839e47dc05b85fb05da02aa0afc0e300d600bc00085570aaa022429684d702871bdc661406581c6019409340f783ce2ffa032c1770002155c2aa80f709f6079c06f81e501c6022403240f782ee00bc00080f701b21bdc0a0c1e700b503662ab855501b103de04480f702da00bc090c0df03ca02240f3819f13a205ca07bc02f000205dc04480f70d1a043637b810783ce330a07bc1cb01c6037c0448def03ca049c0f38065962a03dc0fe8065036103de0da806581d204347498eb103fa2c52017c06503ce00ba032c089006e08ca017c089005e0014661402f806e05dc000855701c6037c0448657005e01945c693130fc648542ef92eb05162dfa017c1770aae15540f08209005e1bea06cc4d3106501960718089024e03640ab820f00c90366000862d006e05dc044865701c6049c25380d9042e041c07b8121014a057c64f412182be32c2083c0370112089408380891969041e285809f0112124c23385610fae1fbc265869701222a7465d850f05b90366044819f02d9019606c816c8003012c000862d00960ec48e983b9080e016e0448cc2809715741d981208023072c11540078182078c0e58065001600440fa91d709b60fcc361805b000e012c106405b828603040e581e300ca00448eb83f30d861b940d6805b001606cc12c847b0422403406b900a8097050c06081cb03c6019400891d707e61b0c0fa84db0dca1eec002840906f2002c03981ad000e096423d8499091a08440a08c25020e012a003c00703063fdc06b8ff08287057c032801123ae0fcc0f180c10396002c0d6814503ad00460f180c1039606b4032800b02862d040088409157e084422d838b1745050e0f180c1039606b40af8b3503c603040e580650016050c0af840903ae0e2c5cc41d783c61b0c10681b383c603040e581ad00ca016c81e80d703c603040e581ad00ca016c81b406582e6075c06081cb0366063c032801f02da1b940f181ad01b1075e11e80c1039606cc0c78065003e05b437287bb0af6078c0d6850b034b1ac40eb8a9d034a0b7211ec1b3031e019400f81e31975019606086e50f76078c0e581ad0a16019c11e8ca904922a6464f8c310aca04741c08064847b03040e580670dca1eec0f181ad0a16057c0be8b0d152a3274616814306790746597821115610366124815f02f9019683d80f101b1016e0bc840900e60e2c02d806501d906b60d680c1031e06cc2964163968e0844562415982b2058c0e885e71de904d609a80d701f2455211ac2351fe508ee07c9034826b04d48b24239a2ce03a48a3423783d20c147fa423581d23fa2119c077039d08c60788f12845f0e5c0214161862a0582115c22b020108b600283dd1af908ae045804308120304044822981162dfa113c0a516f102f665a80a5044901f605e807c8447475403e41ab835601f2008c01100f9015602a807c80a7014c03e407980f201f2110d2d300f900d601a807c80e701cc03e421fa60e01f210dc30700f9085e91d807c842b0bc403e421388ba01f2107d04500f9082e162807c840f229c03e4201907601f20ffc86f00f907ee7c5807c83ef493c03e41f5841e01f20f9c7a900f907c63b3807c83db4bb403e41eb960e01f20f3c2d700f9079685f807c83c73b5403e41e1a4da01f20efc58900f907762c7807c83b3148403e41cb8a4e01f20e4c52500f906ce2b3807c835b162c03e41a7893a01f20c7c59900f905de2cb807c823f164403e411b8ada01f206ac56900f903062cd807c80ef0f0400285ec809b188c026402d805a01f2038c07100ee3c3408a8f1680ef047c08d916680e3455c78080d5228d016602c815700c5016602c8063831e32ea02cc07d00b201dc0b6405980fa063c65d932918c632b42c18013029232d45ff83ef00c6330c0028059178e2a741e7828f0d660dfc0e9856302121c0c41e883f10821d3439387490f0a07b404f80a1044a127c07780eb00e203041a781ac82af3d4403e415380fa07c4093413182be) (ReplayFast.packedGroup 6 0x7347f440358476043a00ec041068e061c11d4015802a000403980ed01d6100c00e85dd101e102422f86130b62034200ec001002a03b40758403007e001408b83d30812010c00080c1000e101c0ed82df1b360fcc80d839e802b1024004cb9d002a025442680dd00ba01846ff80bb000a045c0008009003a00ec1e9827d072e00d40978067009e018c0ec865b029e01d4019c0330315018e03386c300c6029c032825904221ac423d4065a002411c0c28f1a80c71b0c0008701009501861c887f280bb0174318805d173a000430a80d10b52184a02ecb9d002a025406e80db00ba17dc030861500021a0a030c005022e0f4c15e8409080e016c1c983b505be366c069405d8176001400083d300ba16cc030860100ee0a6c02d829f029d017602e8061876e4be202ec3d30c62180201ac5f70cf50056039803b0002053407780150022076c204401780b614b2006c10b00b606ec1ba84e9007e00d4033800d002e03ac102804102e20664015805d1056065202ec1bb00b900360dd8375007e016c006800f06ea00fc0b88079057500360068073029900d60dd8375007e003400780351a2e01841b8814c80c306ec01a84e90b920aec0b84035842606ec02d852d09fe4ca40bd803480bb016c38383a08083010411a404581ae3ac2015c02b02e900e603181108067035c036402d80021a1413386828057035c04f40198392072c06b802d003200ac20480330382022c2f88147006f102401b85e50bee17e48ad90ed00c218cc88440378c264a1402e4033805a072400c80650daa0112015c02d0812006406b81c90d86051c07c915680330064015808b011d00ae00c802d006e102406b81c9000202a4047807f038206ec042809f008200cc2a1854906de03548f386870d0a00e40b38659005605bc3f385fd06e500ce0e4808f037602140e0807f08120004055854b0aa2479c34386850072059c01587e709e60dca015c0010b660c24720809d07f21cac0158b4f0066026c04180c2815700040c740a9803200dc0668019006e00b406b81c10082027c37580010152177c34340a98812000435790c7067e020a04fc0f922490066016840901ae072c00c81c10376022c05c85db00bb360c2ee805d0b6a3fbc865912901070c4c5af405d86de222200cc001039200b401b840903d603bc076809500ba071c00c812b01b6095c041816900de00143f1822080df10240b94019817217642ed80191701017600081cb039200b407780ed012a027c20481b702ca06ac0ad8027008e01740df8f8307ba066a02ec00101de0594076809502b6009c02381eb050609444264037805a000401b8615016e017c045816502b6046407780ed008e057201bc02d081200da016c001038a06f402e802d016e042a016c001038a042c02e802d038a0724057405d805a07140e4805d071e01ba022c6c3008901be36180a880bb07140e480cd005a01741c4806f0bb23364054406f844605ca02ec02d039600040de81c504a6053c02e801902e501761cd85d919b2184c2fd85b500ba0882016c1cb000200b40e281bd03860e5c1c981fb03ee042c129814f0156176466c806e81570004076810b00e603bc04a8155026d00b60558397000207141c981c9110a0e340e580b1008a00b4323865b017b1b2c0a740b180021854038c29900e102ae00081c5037a0724055810b016e02be09c80a8815700b432381728153051c022409988123292047c001021501ae06b852d03be01ac044c0010236063a035c52d00d64ca401680670002087c036836f0cb6053c03ac2ad04220682035c00100d60e7c1ce81f10d9201cc0a781e90d0613f4037c6cb008901ae204827300cb035c07d8eea80c7035c07d8ee0805b0004016405b8002001a011c0010045010607c80d71fd900d601a800101f208e201ac00122ce035c8ab402f8002001c008802f006a072402081cf016618542d3808b023203bc0238cc306de00140c886ff0482088419b81c704320136092804b825a011607d8150808300d401bc0010452042a01ac001000e00c4008402f80220004003802f006314b410f836f198500be0008007002207140858011196a06f40e281810002073c30a85b30b4e17ec1ca827d0d5600c434c82dc8027000407640118182000604481e7195a04c40448001002646f404481e7023e01640008011006e46fc0178077008a05ca017c08903ce00048df91e900d5004e04481e700b200048fb8040802307fc0ec80110112082c8e080408023176c0204001802200bc0f3808900b22c5465680c9002605b4000819f024e03840268f6a802702240f38cad009607240984011809600bc0f380370112089401a801300b6049c58a8cad000207540a9844f153a067c16e856500ce00440e48cb5017a32ec34c80ae80b700d4009804b0a16079c01b8089162a32b42c2800100b602f40e5815702da32ec661819f0f76069202dc0e103ce00dc044805b033e08a4033400183ce0004044812880b742042478f66809b03a40588f66809700bc0258041811208ac0b681e70002010407f404b8112079c02c4041833e47140b94035811203da017c02f0bf600d407082ed011200dc03b81e70c2a022c0b68bff0b76330c4e882230c7607840cf4035806e00bc2d8800101ca16dc04481e7006a047c0ee80770082012c661811f0112)) (q (ReplayFast.packedGroup 6 0x3404480190036005c0ec8003000a1b2402983910066053c0338075012613fc365804a800b05cc001c0030cf20024000800d0032006c13b800f000a01240054003806e009400680010d06002401b8019003609f400780890022076400f800300a60e442ce80ef00ce09ac0358043007d000e00881d9001a00040048019003609f40078015061e000c100801d0055000e0068001004600e4001803d0d9900560068001006e0044507800f011201ac099813d007d00260068013001e185403d8037001217dc30985a902e6015433b4009800203b40778013001e185403d82010d0600b400c82bf003605cc92e800880270034047400f806e077c012400b80020034077800f0022003401b8001012a001c29681df043e0224100836f017e09ac0148047007200ac66186830016141c08e814f02b2000c01f83190baa2572007c013001b00040088037000e14b40ef802100f605cc0108011006e000420480070a5a077c031805300f6019c006808716420a0436480370266000401a8171026a01d40f9816b080100360068021002200dc00080070a5a077c03d8053002900360008007006e0084008852d00c6003c6ae805300ce003401a402180b6008401b8011000200c2010c021006e05b400880010812001c59082810a5a077c044821502660c14364823703d23fec08a8fee8043004402d8037001e005c0ef80891aba000430a800d006a05b200ec11d001500661bc8409004200ec0008019003a03f4507403b80423f2c00e80371419008601d804100423f2c01d837f18c5008601d8fcb19861b8436a837900a206bc65d857f0f76024465a869d00422c54065813f2092067a010ccbb00ae01340108a9c80a300ec020c03702d9008609d8040803b0dfc0c086d50dd60de40ef8051004209cc6328c631b3e1eec0368091000217342d9860900fa455c27f8d4f02160074040805c80a3077c1c0800100a2085461b405183be00040bf818e809b0fec08284d880830b840fc403b8032009602d8024806b00d40b84027802e077c10040178022009c00b402b844a01440008ca5009a078c031803b0056019c2048281072204cc3da804080a3329401580670002013403181e3007602641c887b50266014407d803e80a300ac099804f80c23a82026c001194a00ac027403b994a00ac000801100aa001c296821f03be150c00a85cf0d0a003469f40158076028c0168e0f002900ee01580550955009e0158019039200ec02681bd000203bc076809500d2023c30a80b300be04640258047004e056c0a3404d80a2006405980b700760724000804c80a30004085803b811600640158b7e806f0064017802b805600640008409072e0e341178615110a01c2015c1c90021002e028800b00b601941038073005600ec0e88083006e2ad201dc03b19f501ce029806580b6002c028801900f232bc0398ab519ce33dc60a810907de029403f8b350422161c7d982c700ca04ca03fc07900fe33ec0288ab503a632bc0398c1508120de4707932924ba024c5ed8c7d07a204ec35980f5189101fe03c805b19ee339c0288ab5195e002c01b8e0f24ba2f6c1e880a10a1e312201bc03704222cd203cc00106de087c015c08d00b6002c0288019005605f403c402b86de0004028800b00b602340c7857b003201cc8eb81f507ca0fcc34b802b02f21b0c10681d1028a40a403f8083955e0844089407fa61a1fdc3fe870f0fda1d8441f81f90e06291453a82d5040501e65868ca7019632a2005c001000e0064033820701aa0004512821f003201444c480670022142c513800b095222ac51683351b3e2792028c0010032018c027c007004900ee67b803781962cd2015c20d068500962968010803f0004003801f23ee00642968096803f0dbc000821e8033000406081cb0392006401d81c50382022c0428409003e00940f68b8d032e0004116806d06021b0c02884090bf62ddc14c8227006d00960e4803b00020714204808b0032013c012802b172a01e489886cb226501e637086d522d500ae01586e10269013e0e5800100760714042808b038200640e4865b018a01e4001804f0cb62e541c191330dc245aa03cc4090cb600042da8134804b022c0dd81c5003200040e581c91eca0b7c95f8239028e00941218372803f00ec0e2840900fe07040dd801e80a30a6411c401f803200040e581c90402086c2a5801f016a479c7e386c30cb616d40a3916a8077000401d8083039600ec00081c90216026c02586c3172a0e3c03c403b800207240668051029e00ec919804a80a31a5c0288091013901460e580010392033400c86e10d96006c02581bd03861de4022803f0006014418c8ef5099230bc671903f015902760e480010396033403c8389072a1b2c056804a8077072400080cd01da03bc04a809d03da023436a801b03862e3405f803b00e6027c1c483950531027e0e581c90372094a04ec1cb0cb60b7c1ca80788137000405e81cb034e026c32d809d072a0b7c085409d8396026c0d380788137069c041c0d5003e063a03cc10b003601e437082df029d01e6085801b0dc21b5402f814f0f36012a036c14b044501963828c7c80c7046c10f4035806a060c020406181ae3a7a02ec7a5066e0a1201ac10f01ae00d2027c161243d0116022903101e23aca022c0fb0089010e1d38188807f) (q (ReplayFast.packedGroup 2 0x223401992eb0009002e0018013039e009c03b800703e20162003c0110006004c0e7802700ee0004004806f050216cc02f803702da003c0448007005e1a941c8813300d608da002c037000605b400080ef000a03b2001c0010006003408540058036068c0c68199008a087402740038012003c00880370002) (ReplayFast.packedGroup 1 0x6e0004001816d0026073c0138077000e07c4006800b000a067c0194005801a001c00880030026073c01380770b66002402f8001171a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33124 : (runProg 6 (evenMask 217) (s33124,get4 s33124 0) p33124).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h63 h64 h72 h80 h88 h98 h100 h103 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s33124 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z7288,(R u1 Z3 1)⟩,⟨Z748,(R (R Z5002 u32 32) u100 100),Z748,Z748⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5540 u32 32) u62 62),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6412 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4160 u103 103),(R (R Z7449 u80 80) u98 98),(R u72 Z173 72)⟩,⟨Z1035,(R Z5122 u48 48),Z1035,Z1035⟩,⟨(R u35 Z1983 35),(R Z5689 u56 56),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6674,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z459,(R Z4392 u103 103),(R (R Z7645 u88 88) u98 98),Z459⟩,⟨(R u93 Z1281 93),Z5251,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u99 99),(R Z5839 u56 56),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6846 u98 98),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z565,Z4904,Z565,Z565⟩,⟨(R u60 Z1429 60),(R (R (R Z5371 u20 20) u32 32) u62 62),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2395 45),Z6150,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,Z7092,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7313,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5025 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u35 Z1773 35),(R (R Z5582 u56 56) u62 62),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2708 113),(R Z6468 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,(R Z4216 u100 100),(R Z7486 u80 80),Z267⟩,⟨Z1102,(R (R Z5149 u100 100) u103 103),Z1102,Z1102⟩,⟨(R u72 Z2072 72),(R (R Z5720 u32 32) u48 48),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2990,Z6756,Z2990,Z2990⟩⟩,⟨⟨Z498,(R Z4462 u62 62),(R Z7689 u98 98),Z498⟩,⟨Z1332,(R (R Z5272 u48 48) u100 100),Z1332,Z1332⟩,⟨Z2269,Z5986,Z2269,Z2269⟩,⟨Z3357,Z6904,Z3357,Z3357⟩⟩,⟨⟨Z581,(R Z4929 u103 103),Z581,Z581⟩,⟨(R Z1464 u124 124),(R (R Z5404 u20 20) u56 56),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2494 49),Z6218,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3575,Z7168,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,Z7380,(R u65 Z63 65)⟩,⟨Z934,(R Z5062 u32 32),Z934,Z934⟩,⟨Z1830,(R (R Z5615 u62 62) u100 100),Z1830,Z1830⟩,⟨Z2771,(R Z6538 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z300,(R Z4280 u20 20),Z7516,Z300⟩,⟨(R Z1142 u88 88),(R (R Z5183 u48 48) u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2145,(R (R (R Z5745 u32 32) u48 48) u62 62),Z2145,Z2145⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6781 u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z518,(R (R Z4533 u32 32) u48 48),(R Z7743 u98 98),Z518⟩,⟨Z1358,(R Z5301 u62 62),Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6034,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3422,(R Z6995 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z606,Z4957,Z606,Z606⟩,⟨(R u93 Z1495 93),(R (R Z5454 u32 32) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R Z7200 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R Z4102 u48 48),(R Z7419 u80 80),(R u35 (R u1 Z104 1) 35)⟩,⟨Z981,Z5090,Z981,Z981⟩,⟨Z1943,(R (R Z5658 u32 32) u48 48),Z1943,Z1943⟩,⟨Z2803,Z6608,Z2803,Z2803⟩⟩,⟨⟨(R u72 Z386 72),Z4346,(R Z7571 u88 88),(R u72 Z386 72)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨(R Z2184 u98 98),(R (R (R Z5781 u48 48) u62 62) u100 100),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R (R Z6819 u88 88) u98 98),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z544,(R (R Z4634 u56 56) u103 103),Z7799,Z544⟩,⟨Z1395,(R (R Z5342 u20 20) u100 100),Z1395,Z1395⟩,⟨(R u45 Z2334 45),Z6090,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3467,(R Z7068 u80 80),Z3467,Z3467⟩⟩,⟨⟨Z671,(R Z4981 u100 100),Z671,Z671⟩,⟨(R u93 Z1535 93),(R (R Z5499 u48 48) u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2555 113),(R Z6341 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,Z7241,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3739,(R Z7296 u80 80),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z772 u80 80),(R Z5006 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5547 u56 56) u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2661,Z6426,Z2661,Z2661⟩⟩,⟨⟨Z181,(R Z4174 u56 56),(R Z7464 u80 80),Z181⟩,⟨(R Z1040 u88 88),(R Z5128 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1990 35),(R (R Z5698 u48 48) u56 56),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2893,Z6684,Z2893,Z2893⟩⟩,⟨⟨Z472,(R Z4416 u62 62),(R (R Z7650 u88 88) u98 98),Z472⟩,⟨(R u93 Z1293 93),(R (R Z5258 u32 32) u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2241 u99 99),(R (R Z5858 u56 56) u62 62),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3320,Z6859,Z3320,Z3320⟩⟩,⟨⟨Z569,(R Z4913 u103 103),Z569,Z569⟩,⟨Z1442,(R (R Z5376 u20 20) u100 100),Z1442,Z1442⟩,⟨(R u109 Z2409 109),Z6172,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,(R Z7111 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3824,(R Z7341 u88 88),Z35⟩,⟨(R Z906 u20 20),(R (R Z5031 u48 48) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5594 u56 56),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2726 113),(R Z6478 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4246 u62 62),Z7494,(R u72 Z275 72)⟩,⟨Z1111,(R (R Z5155 u62 62) u100 100),Z1111,Z1111⟩,⟨(R u45 Z2084 45),(R (R Z5726 u32 32) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u124 124),Z6765,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z502,Z4490,(R Z7694 u98 98),Z502⟩,⟨Z1342,(R Z5281 u56 56),Z1342,Z1342⟩,⟨(R (R Z2289 u100 100) u124 124),Z5998,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3368,Z6914,Z3368,Z3368⟩⟩,⟨⟨Z585,(R Z4933 u56 56),Z585,Z585⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5413 u20 20) u56 56) u62 62),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2507 113),Z6244,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,Z7182,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4054,Z7395,(R u65 Z69 65)⟩,⟨(R Z958 u20 20),(R Z5069 u56 56),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1834,(R (R Z5630 u62 62) u103 103),Z1834,Z1834⟩,⟨Z2775,(R Z6546 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z320,(R (R Z4306 u20 20) u62 62),(R Z7527 u98 98),Z320⟩,⟨(R Z1147 u88 88),(R Z5194 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R (R Z5759 u62 62) u100 100),Z2156,Z2156⟩,⟨(R Z3051 u127 127),(R Z6786 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z525,(R (R Z4540 u32 32) u56 56),(R Z7748 u98 98),Z525⟩,⟨Z1368,(R Z5313 u20 20),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z6050,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,Z7016,Z3434,Z3434⟩⟩,⟨⟨(R Z613 u80 80),(R Z4962 u56 56),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1500,(R (R Z5462 u32 32) u62 62),Z1500,Z1500⟩,⟨(R u49 Z2524 49),(R Z6298 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,Z7207,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4114 u62 62),(R (R Z7430 u80 80) u88 88),(R u65 Z125 65)⟩,⟨Z985,Z5095,Z985,Z985⟩,⟨Z1948,(R Z5666 u100 100),Z1948,Z1948⟩,⟨Z2817,Z6617,Z2817,Z2817⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4356 u56 56),(R Z7591 u98 98),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1195 u88 88),Z5228,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2188 u98 98),(R Z5797 u48 48),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6827 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z550,(R Z4654 u48 48),Z7810,Z550⟩,⟨Z1403,(R (R Z5352 u20 20) u32 32),Z1403,Z1403⟩,⟨(R u109 Z2357 109),Z6114,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,(R Z7075 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z694,Z4985,Z694,Z694⟩,⟨(R u29 Z1565 29),(R Z5517 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6354 u88 88),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,⟨Z3691,(R Z7249 u98 98),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7301 u80 80),(R u65 Z22 65)⟩,⟨Z778,(R (R Z5013 u100 100) u103 103),Z778,Z778⟩,⟨Z1723,(R Z5560 u103 103),Z1723,Z1723⟩,⟨(R Z2677 u100 100),Z6436,(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4192 u20 20),(R Z7470 u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R Z5134 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,(R (R (R Z5709 u32 32) u100 100) u103 103),Z2001,Z2001⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z486,(R Z4430 u100 100),(R Z7667 u88 88),Z486⟩,⟨Z1315,(R Z5262 u32 32),Z1315,Z1315⟩,⟨Z2246,Z5962,Z2246,Z2246⟩,⟨Z3335,Z6864,Z3335,Z3335⟩⟩,⟨⟨Z573,(R Z4919 u62 62),Z573,Z573⟩,⟨Z1450,(R (R Z5385 u20 20) u48 48),Z1450,Z1450⟩,⟨Z2472,(R Z6188 u88 88),Z2472,Z2472⟩,⟨Z3563,(R Z7131 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R Z7354 u98 98),(R u1 Z39 1)⟩,⟨Z921,(R Z5038 u56 56),Z921,Z921⟩,⟨(R u35 Z1822 35),(R Z5602 u32 32),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R Z2757 u56 56),(R Z6488 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4260 u20 20),(R (R Z7502 u88 88) u98 98),(R u72 Z284 72)⟩,⟨Z1120,(R Z5166 u103 103),Z1120,Z1120⟩,⟨(R u109 Z2115 109),(R Z5732 u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6769 u98 98),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z507,(R Z4496 u48 48),Z7709,Z507⟩,⟨Z1348,(R (R Z5287 u48 48) u103 103),Z1348,Z1348⟩,⟨(R (R Z2294 u100 100) u124 124),Z6006,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3378,(R Z6941 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z591,(R Z4939 u20 20),Z591,Z591⟩,⟨(R u93 Z1487 93),(R Z5433 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z6254 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3593,(R Z7191 u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,(R Z7403 u80 80),(R u1 Z90 1)⟩,⟨Z967,(R Z5076 u20 20),Z967,Z967⟩,⟨(R u45 Z1886 45),(R Z5641 u62 62),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2781,(R Z6556 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z328 72),Z4318,Z7541,(R u72 Z328 72)⟩,⟨Z1154,(R (R Z5200 u20 20) u103 103),Z1154,Z1154⟩,⟨Z2162,(R (R (R Z5766 u62 62) u100 100) u103 103),Z2162,Z2162⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6790 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z533,(R (R Z4558 u100 100) u103 103),(R Z7752 u98 98),Z533⟩,⟨Z1377,(R (R Z5319 u20 20) u103 103),Z1377,Z1377⟩,⟨(R u109 Z2321 109),(R Z6064 u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3455,Z7029,Z3455,Z3455⟩⟩,⟨⟨Z618,(R Z4969 u100 100),Z618,Z618⟩,⟨(R u93 Z1527 93),(R (R Z5469 u56 56) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R (R Z6312 u80 80) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3651,Z7216,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4132,(R Z7437 u80 80),Z141⟩,⟨Z1018,(R Z5100 u62 62),Z1018,Z1018⟩,⟨Z1966,(R Z5675 u48 48),Z1966,Z1966⟩,⟨(R Z2836 u103 103),Z6645,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z406,Z4374,Z7609,Z406⟩,⟨(R Z1199 u88 88),(R Z5236 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u35 Z2204 35),(R (R Z5807 u48 48) u56 56),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6835,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z557,(R Z4678 u56 56),Z7823,Z557⟩,⟨Z1409,(R (R Z5358 u20 20) u48 48),Z1409,Z1409⟩,⟨(R u109 Z2361 109),(R Z6124 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,Z7082,Z3496,Z3496⟩⟩,⟨⟨(R Z718 u80 80),(R Z4991 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5527 u48 48),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6372,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,⟨Z3713,(R Z7255 u98 98),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,Z7307,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5017 u56 56) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u33 33),(R Z5568 u56 56),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2681,(R (R Z6454 u88 88) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R Z7476 u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R Z5142 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z5713 u32 32) u56 56) u100 100),(R (R (R Z2055 u8 8) u48 48) u56 56),(R (R (R Z2055 u8 8) u48 48) u56 56)⟩,⟨(R u60 Z2962 60),Z6748,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z492,Z4446,(R Z7671 u88 88),Z492⟩,⟨Z1327,(R Z5268 u100 100),Z1327,Z1327⟩,⟨Z2257,Z5978,Z2257,Z2257⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨Z577,Z4925,Z577,Z577⟩,⟨Z1460,(R (R (R Z5395 u20 20) u62 62) u103 103),Z1460,Z1460⟩,⟨(R (R Z2485 u80 80) u128 128),Z6208,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3569,Z7152,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,Z7371,(R u1 Z43 1)⟩,⟨Z930,(R (R Z5047 u48 48) u56 56),Z930,Z930⟩,⟨(R u35 Z1826 35),(R Z5608 u100 100),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2764,Z6514,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4270 u20 20) u32 32),(R Z7509 u88 88),(R u72 Z288 72)⟩,⟨Z1138,(R Z5174 u56 56),Z1138,Z1138⟩,⟨(R u109 Z2128 109),(R (R Z5738 u32 32) u48 48),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3018 63),Z6774,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z511,(R (R Z4524 u32 32) u103 103),Z7725,Z511⟩,⟨Z1354,(R Z5293 u48 48),Z1354,Z1354⟩,⟨(R u45 Z2302 45),Z6016,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3388,Z6956,Z3388,Z3388⟩⟩,⟨⟨Z599,(R (R Z4947 u20 20) u48 48),Z599,Z599⟩,⟨(R u93 Z1491 93),(R Z5444 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7196 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4078 u32 32),(R Z7408 u80 80),(R u1 Z100 1)⟩,⟨Z971,(R (R Z5083 u20 20) u48 48),Z971,Z971⟩,⟨Z1931,(R (R Z5653 u32 32) u100 100),Z1931,Z1931⟩,⟨Z2785,(R Z6564 u98 98),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z334 72),Z4334,Z7546,(R u72 Z334 72)⟩,⟨Z1167,(R (R Z5204 u20 20) u56 56),Z1167,Z1167⟩,⟨Z2175,(R (R Z5774 u48 48) u100 100),Z2175,Z2175⟩,⟨(R u60 Z3061 60),Z6803,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z539,(R (R Z4576 u56 56) u100 100),(R Z7761 u98 98),Z539⟩,⟨Z1383,(R (R Z5335 u20 20) u48 48),Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3462,Z7050,Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4974 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z6328 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3675,(R Z7232 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4142,(R Z7442 u80 80),(R Z165 u20 20)⟩,⟨Z1025,(R Z5111 u56 56),Z1025,Z1025⟩,⟨Z1974,(R (R Z5682 u48 48) u103 103),Z1974,Z1974⟩,⟨Z2867,Z6660,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z440 65),(R Z4384 u100 100),Z7625,(R u65 Z440 65)⟩,⟨(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),(R Z5243 u56 56),(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1226 u8 8) u20 20) u32 32) u56 56)⟩,⟨Z2218,(R (R Z5824 u56 56) u103 103),Z2218,Z2218⟩,⟨(R Z3206 u128 128),(R Z6842 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z561,(R (R Z4696 u48 48) u56 56),Z7835,Z561⟩,⟨Z1413,(R (R Z5366 u20 20) u32 32),Z1413,Z1413⟩,⟨(R u109 Z2365 109),Z6138,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3503,Z7088,Z3503,Z3503⟩⟩,⟨⟨Z722,Z4996,Z722,Z722⟩,⟨(R u93 Z1590 93),(R Z5533 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2603 113),(R Z6402 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3719,Z7272,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,Z7290,(R u1 Z4 1)⟩,⟨Z750,(R Z5003 u32 32),Z750,Z750⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5543 u100 100) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2626 u99 99),Z6418,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z175,Z4162,(R (R Z7450 u80 80) u98 98),Z175⟩,⟨(R Z1036 u88 88),(R Z5123 u56 56),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u35 Z1984 35),(R Z5693 u48 48),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6678,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z462,(R Z4404 u48 48),(R (R Z7646 u88 88) u98 98),Z462⟩,⟨(R u93 Z1286 93),Z5252,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u99 99),(R Z5841 u62 62),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6856,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z566,Z4906,Z566,Z566⟩,⟨(R (R Z1434 u20 20) u32 32),(R (R Z5373 u20 20) u100 100),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6154,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3533,Z7093,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,Z7314,(R u65 Z31 65)⟩,⟨Z883,(R Z5027 u62 62),Z883,Z883⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5587 u32 32),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2713 113),(R Z6470 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4236 u48 48),Z7490,(R Z268 u8 8)⟩,⟨Z1106,(R Z5150 u100 100),Z1106,Z1106⟩,⟨(R u72 Z2076 72),(R (R Z5721 u32 32) u56 56),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2991,Z6757,Z2991,Z2991⟩⟩,⟨⟨Z499,(R Z4470 u32 32),(R Z7690 u98 98),Z499⟩,⟨Z1333,(R (R Z5273 u56 56) u100 100),Z1333,Z1333⟩,⟨Z2272,Z5988,Z2272,Z2272⟩,⟨Z3359,(R Z6905 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z582,Z4930,Z582,Z582⟩,⟨(R Z1465 u124 124),(R (R Z5406 u20 20) u62 62),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u49 Z2498 49),Z6228,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3578,(R Z7173 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,Z7381,(R u65 Z64 65)⟩,⟨Z936,(R Z5063 u100 100),Z936,Z936⟩,⟨Z1831,Z5618,Z1831,Z1831⟩,⟨Z2772,(R Z6540 u98 98),Z2772,Z2772⟩⟩,⟨⟨Z314,(R Z4290 u20 20),(R Z7523 u98 98),Z314⟩,⟨(R Z1143 u88 88),(R (R Z5185 u48 48) u62 62),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,(R (R (R Z5748 u32 32) u56 56) u62 62),Z2150,Z2150⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6782 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z519,(R (R Z4534 u32 32) u48 48),(R Z7744 u98 98),Z519⟩,⟨Z1359,(R (R Z5303 u48 48) u56 56),Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6038,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3427,(R Z6997 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z607,(R Z4958 u103 103),Z607,Z607⟩,⟨(R u93 Z1496 93),(R Z5455 u32 32),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z6286,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,Z7202,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u48 48),(R Z7421 u80 80),(R u65 Z115 65)⟩,⟨Z982,(R Z5091 u32 32),Z982,Z982⟩,⟨Z1945,(R (R Z5659 u32 32) u56 56),Z1945,Z1945⟩,⟨(R u63 Z2804 63),Z6610,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4350 u48 48),(R Z7575 u88 88),(R u72 Z392 72)⟩,⟨Z1191,(R Z5217 u48 48),Z1191,Z1191⟩,⟨Z2185,(R (R (R Z5784 u56 56) u62 62) u100 100),Z2185,Z2185⟩,⟨(R u60 Z3066 60),(R Z6821 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z545,(R (R Z4636 u56 56) u103 103),Z7804,Z545⟩,⟨Z1396,(R Z5345 u20 20),Z1396,Z1396⟩,⟨(R u45 Z2336 45),Z6094,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3469,(R Z7069 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z682,Z4982,Z682,Z682⟩,⟨(R u93 Z1536 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2557 113),(R Z6342 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3688,Z7242,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R (R Z7297 u80 80) u98 98),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R Z5007 u32 32) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5549 u62 62) u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2667,Z6428,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z184 72),(R Z4176 u56 56),(R Z7466 u80 80),(R u72 Z184 72)⟩,⟨(R Z1041 u88 88),Z5131,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1994 35),(R (R Z5700 u48 48) u62 62),(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R u113 Z2921 113),Z6693,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4422,(R Z7660 u88 88),Z475⟩,⟨(R u93 Z1299 93),(R Z5259 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2242,(R (R (R Z5864 u48 48) u56 56) u62 62),Z2242,Z2242⟩,⟨Z3325,Z6860,Z3325,Z3325⟩⟩,⟨⟨Z570,Z4915,Z570,Z570⟩,⟨Z1444,(R (R (R Z5377 u20 20) u48 48) u100 100),Z1444,Z1444⟩,⟨(R u109 Z2412 109),Z6182,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3546,(R Z7114 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,Z7347,(R u1 Z36 1)⟩,⟨(R Z907 u20 20),(R (R Z5032 u56 56) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u35 Z1819 35),(R (R Z5598 u32 32) u100 100),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2731,(R Z6480 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z276 72),(R Z4254 u20 20),Z7495,(R u72 Z276 72)⟩,⟨Z1114,Z5158,Z1114,Z1114⟩,⟨(R u45 Z2089 45),(R (R (R Z5727 u32 32) u48 48) u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2996 u124 124),Z6766,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z503,Z4492,(R Z7695 u98 98),Z503⟩,⟨Z1343,(R Z5283 u62 62),Z1343,Z1343⟩,⟨(R Z2291 u124 124),Z6000,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3372,(R Z6932 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z588,(R Z4935 u62 62),Z588,Z588⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z6246 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3586,(R Z7188 u80 80),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4058 u20 20),(R Z7398 u80 80),(R Z87 u98 98)⟩,⟨(R Z959 u20 20),(R Z5073 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(R Z5633 u48 48),Z1837,Z1837⟩,⟨Z2776,(R Z6548 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4308 u20 20) u62 62),(R Z7528 u98 98),(R Z321 u8 8)⟩,⟨Z1148,(R Z5195 u20 20),Z1148,Z1148⟩,⟨Z2157,(R (R Z5762 u100 100) u103 103),Z2157,Z2157⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6787 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z528,(R (R Z4546 u32 32) u62 62),(R Z7749 u98 98),Z528⟩,⟨Z1369,(R (R Z5316 u20 20) u32 32),Z1369,Z1369⟩,⟨(R u109 Z2318 109),(R Z6054 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3451,Z7024,Z3451,Z3451⟩⟩,⟨⟨(R Z614 u80 80),(R Z4964 u62 62),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5464 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R Z6300 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,Z7208,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4122,(R (R Z7431 u80 80) u88 88),(R u65 Z126 65)⟩,⟨Z986,Z5096,Z986,Z986⟩,⟨Z1950,(R (R Z5667 u48 48) u100 100),Z1950,Z1950⟩,⟨Z2820,Z6630,Z2820,Z2820⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4362 u62 62),(R Z7593 u98 98),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1196 u88 88),(R Z5230 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R Z5798 u56 56),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6829 u98 98),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z551,(R Z4656 u48 48),Z7815,Z551⟩,⟨Z1406,(R (R Z5353 u20 20) u100 100),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z6118,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3489,(R Z7076 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z695,(R Z4986 u48 48),Z695,Z695⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5521 u32 32),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2579 49),(R Z6362 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,(R Z7250 u98 98),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R Z7302 u80 80),(R u65 Z23 65)⟩,⟨(R (R (R Z802 u8 8) u32 32) u48 48),(R Z5014 u100 100),(R (R (R Z802 u8 8) u32 32) u48 48),(R (R (R Z802 u8 8) u32 32) u48 48)⟩,⟨Z1729,(R (R Z5562 u56 56) u103 103),Z1729,Z1729⟩,⟨(R (R Z2678 u100 100) u124 124),Z6440,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z218,Z4194,(R Z7471 u80 80),Z218⟩,⟨(R u93 Z1076 93),(R (R Z5138 u32 32) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,(R (R Z5710 u32 32) u100 100),Z2030,Z2030⟩,⟨(R u113 Z2934 113),(R Z6738 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z488,(R Z4432 u100 100),(R Z7668 u88 88),Z488⟩,⟨Z1321,(R (R Z5263 u32 32) u48 48),Z1321,Z1321⟩,⟨(R u60 Z2250 60),Z5966,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3337,Z6865,Z3337,Z3337⟩⟩,⟨⟨Z574,Z4922,Z574,Z574⟩,⟨Z1451,(R (R Z5386 u20 20) u56 56),Z1451,Z1451⟩,⟨(R Z2482 u128 128),(R Z6194 u98 98),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3564,(R Z7133 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7355 u98 98),(R u1 Z40 1)⟩,⟨Z922,(R Z5040 u62 62),Z922,Z922⟩,⟨(R u35 Z1823 35),(R (R Z5603 u32 32) u48 48),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z6494 u98 98),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4261 u20 20),(R Z7504 u88 88),(R u72 Z285 72)⟩,⟨Z1127,(R (R Z5168 u56 56) u103 103),Z1127,Z1127⟩,⟨(R u109 Z2116 109),(R (R Z5733 u32 32) u48 48),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6771,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z508,(R Z4506 u62 62),Z7710,Z508⟩,⟨Z1349,(R (R Z5288 u56 56) u103 103),Z1349,Z1349⟩,⟨(R u45 Z2298 45),Z6008,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3382,(R Z6944 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z593,(R (R Z4941 u20 20) u32 32),Z593,Z593⟩,⟨(R u93 Z1488 93),Z5434,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R Z6256 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3594,(R (R Z7192 u80 80) u98 98),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4066,(R Z7404 u80 80),(R u1 Z91 1)⟩,⟨Z968,(R (R Z5077 u20 20) u32 32),Z968,Z968⟩,⟨(R u109 Z1906 109),(R (R Z5643 u48 48) u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2782,(R Z6558 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z329 72),(R Z4328 u32 32),Z7542,(R u72 Z329 72)⟩,⟨Z1155,(R Z5201 u20 20),Z1155,Z1155⟩,⟨Z2165,(R (R Z5769 u48 48) u100 100),Z2165,Z2165⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6791 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z534,(R (R Z4560 u100 100) u103 103),(R Z7755 u98 98),Z534⟩,⟨Z1380,(R (R Z5322 u20 20) u48 48),Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6070,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3456,Z7032,Z3456,Z3456⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4970,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5471 u62 62) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),(R Z6318 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3671,Z7224,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4134,(R Z7438 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z1019,(R Z5105 u100 100),Z1019,Z1019⟩,⟨(R Z1971 u98 98),(R Z5676 u56 56),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6654,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4378 u32 32),Z7612,(R u1 Z408 1)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R Z5237 u100 100),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2205,(R (R Z5812 u56 56) u62 62),Z2205,Z2205⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6837,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z558,(R Z4686 u62 62),Z7825,Z558⟩,⟨Z1410,(R (R Z5359 u20 20) u56 56),Z1410,Z1410⟩,⟨(R u109 Z2362 109),Z6128,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,Z7084,Z3498,Z3498⟩⟩,⟨⟨(R Z719 u80 80),(R Z4992 u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5528 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6378,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3715,Z7266,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5019 u62 62) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1736 u33 33),(R Z5573 u56 56),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2682 49),(R (R Z6456 u88 88) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4206,(R Z7477 u80 80),(R u65 Z233 65)⟩,⟨Z1091,(R (R Z5143 u32 32) u48 48),Z1091,Z1091⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z5715 u32 32) u62 62) u100 100),(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨Z2978,(R Z6749 u80 80),Z2978,Z2978⟩⟩,⟨⟨Z495,(R Z4450 u48 48),(R Z7675 u88 88),Z495⟩,⟨Z1328,(R (R Z5269 u100 100) u103 103),Z1328,Z1328⟩,⟨(R u60 Z2258 60),Z5980,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3352,Z6879,Z3352,Z3352⟩⟩,⟨⟨Z578,(R Z4926 u32 32),Z578,Z578⟩,⟨(R Z1461 u124 124),(R (R Z5398 u20 20) u48 48),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6210,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3570,Z7154,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7374,(R u1 Z44 1)⟩,⟨Z931,(R (R Z5049 u48 48) u62 62),Z931,Z931⟩,⟨(R u35 Z1827 35),(R Z5610 u100 100),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4272 u20 20) u32 32),(R Z7512 u98 98),(R u72 Z289 72)⟩,⟨Z1139,(R Z5176 u62 62),Z1139,Z1139⟩,⟨Z2133,(R (R Z5739 u32 32) u56 56),Z2133,Z2133⟩,⟨Z3041,Z6775,Z3041,Z3041⟩⟩,⟨⟨Z512,(R Z4528 u32 32),Z7728,Z512⟩,⟨Z1355,(R Z5294 u56 56),Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z6020,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3390,(R Z6975 u88 88),Z3390,Z3390⟩⟩,⟨⟨Z600,(R (R Z4950 u20 20) u62 62),Z600,Z600⟩,⟨(R u93 Z1492 93),Z5445,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7197 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z4080 u32 32),(R Z7409 u80 80),(R u35 (R u1 Z101 1) 35)⟩,⟨Z972,(R (R Z5084 u20 20) u56 56),Z972,Z972⟩,⟨Z1936,(R Z5654 u32 32),Z1936,Z1936⟩,⟨Z2786,Z6602,Z2786,Z2786⟩⟩,⟨⟨(R Z352 u103 103),Z4336,Z7548,(R Z352 u103 103)⟩,⟨Z1172,(R (R Z5206 u20 20) u62 62),Z1172,Z1172⟩,⟨Z2178,(R (R Z5775 u56 56) u100 100),Z2178,Z2178⟩,⟨(R u60 Z3062 60),(R Z6808 u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z541,(R (R Z4584 u62 62) u100 100),(R Z7764 u98 98),Z541⟩,⟨Z1388,(R (R Z5336 u20 20) u56 56),Z1388,Z1388⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3463,Z7054,Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4975 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5486 u62 62) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2550 113),(R Z6330 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3679,(R Z7233 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4146 u32 32),(R (R Z7445 u80 80) u98 98),(R (R Z166 u8 8) u20 20)⟩,⟨Z1029,(R Z5116 u32 32),Z1029,Z1029⟩,⟨(R Z1975 u98 98),(R (R Z5683 u56 56) u103 103),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2869,Z6664,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z441 65),Z4386,(R Z7636 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),(R Z5245 u62 62),(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56),(R (R (R (R Z1227 u8 8) u20 20) u32 32) u56 56)⟩,⟨Z2219,(R (R Z5826 u62 62) u103 103),Z2219,Z2219⟩,⟨(R Z3207 u128 128),(R Z6843 u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z562,(R (R Z4702 u48 48) u62 62),Z7844,Z562⟩,⟨Z1416,(R (R Z5367 u20 20) u32 32),Z1416,Z1416⟩,⟨Z2382,Z6144,Z2382,Z2382⟩,⟨Z3505,Z7089,Z3505,Z3505⟩⟩,⟨⟨Z724,(R Z4997 u48 48),Z724,Z724⟩,⟨(R u93 Z1591 93),(R (R Z5534 u32 32) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2605 113),(R Z6404 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3722,Z7280,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R Z7293 u80 80),(R u1 Z8 1)⟩,⟨Z767,(R (R Z5004 u32 32) u103 103),Z767,Z767⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5545 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2628,Z6420,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z178 72),Z4166,(R (R Z7451 u80 80) u98 98),(R u72 Z178 72)⟩,⟨(R Z1037 u88 88),(R Z5125 u62 62),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1987,(R Z5694 u56 56),Z1987,Z1987⟩,⟨(R (R Z2891 u88 88) u128 128),Z6681,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z466,(R Z4406 u56 56),(R (R Z7648 u88 88) u98 98),Z466⟩,⟨(R u93 Z1287 93),(R Z5253 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2239 u99 99),(R (R Z5845 u48 48) u62 62),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩,⟨⟨Z567,(R Z4910 u32 32),Z567,Z567⟩,⟨Z1440,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1440,Z1440⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3540,Z7100,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7318,(R u65 Z32 65)⟩,⟨Z900,(R Z5029 u103 103),Z900,Z900⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5592,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2714 113),(R Z6472 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4238 u56 56),(R Z7491 u98 98),(R Z269 u8 8)⟩,⟨Z1107,(R (R Z5152 u48 48) u100 100),Z1107,Z1107⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5723 u32 32) u62 62),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2993 u124 124),Z6761,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z500,(R Z4476 u100 100),(R Z7691 u98 98),Z500⟩,⟨Z1335,(R (R Z5275 u62 62) u100 100),Z1335,Z1335⟩,⟨Z2275,(R Z5990 u98 98),Z2275,Z2275⟩,⟨Z3363,(R Z6907 u98 98),Z3363,Z3363⟩⟩,⟨⟨Z583,Z4931,Z583,Z583⟩,⟨(R u29 Z1473 29),(R (R (R Z5408 u20 20) u48 48) u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R Z6234 u80 80),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3581,Z7177,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,Z7390,(R u65 Z66 65)⟩,⟨Z953,(R Z5065 u103 103),Z953,Z953⟩,⟨Z1832,(R Z5620 u48 48),Z1832,Z1832⟩,⟨Z2773,(R Z6542 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z315,(R (R Z4294 u20 20) u48 48),(R Z7524 u98 98),Z315⟩,⟨(R Z1144 u88 88),(R (R Z5188 u56 56) u62 62),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,(R Z5754 u100 100),Z2151,Z2151⟩,⟨(R Z3049 u124 124),(R (R Z6783 u80 80) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z522,(R (R Z4536 u32 32) u48 48),(R Z7745 u98 98),Z522⟩,⟨Z1360,(R (R Z5305 u48 48) u62 62),Z1360,Z1360⟩,⟨(R u109 Z2315 109),(R Z6042 u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,(R Z6999 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z611,Z4960,Z611,Z611⟩,⟨(R u93 Z1497 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6288,Z2522,Z2522⟩,⟨Z3641,(R Z7203 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u56 56),(R (R (R Z7424 u80 80) u88 88) u98 98),(R u65 Z116 65)⟩,⟨Z983,Z5093,Z983,Z983⟩,⟨Z1946,(R (R Z5661 u32 32) u62 62),Z1946,Z1946⟩,⟨(R u63 Z2807 63),Z6614,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4352 u48 48),(R Z7589 u98 98),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1192,(R Z5225 u100 100),Z1192,Z1192⟩,⟨(R Z2186 u98 98),(R (R Z5792 u56 56) u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z3067 60),(R Z6822 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z546,(R (R Z4642 u62 62) u103 103),Z7805,Z546⟩,⟨Z1400,(R (R Z5347 u20 20) u48 48),Z1400,Z1400⟩,⟨(R u45 Z2338 45),Z6106,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3470,(R (R Z7070 u80 80) u88 88),Z3470,Z3470⟩⟩,⟨⟨Z692,(R Z4983 u103 103),Z692,Z692⟩,⟨Z1553,(R (R Z5504 u56 56) u62 62),Z1553,Z1553⟩,⟨Z2575,(R Z6344 u80 80),Z2575,Z2575⟩,⟨Z3689,Z7244,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7299 u80 80),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R (R Z5008 u32 32) u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5554 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2675 u100 100) u124 124),Z6430,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4182 u62 62),(R Z7468 u80 80),(R Z191 u100 100)⟩,⟨Z1042,Z5132,Z1042,Z1042⟩,⟨(R u35 Z1995 35),(R (R Z5703 u56 56) u62 62),(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨(R u113 Z2927 113),Z6694,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,(R Z4426 u32 32),(R Z7664 u88 88),Z478⟩,⟨Z1304,(R (R Z5260 u32 32) u103 103),Z1304,Z1304⟩,⟨Z2244,Z5954,Z2244,Z2244⟩,⟨Z3328,Z6861,Z3328,Z3328⟩⟩,⟨⟨Z571,(R Z4916 u48 48),Z571,Z571⟩,⟨Z1445,(R (R (R Z5378 u20 20) u56 56) u100 100),Z1445,Z1445⟩,⟨(R u109 Z2421 109),Z6184,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3547,(R Z7118 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,Z7349,(R u1 Z37 1)⟩,⟨Z908,(R (R Z5034 u62 62) u103 103),Z908,Z908⟩,⟨(R u35 Z1820 35),(R (R Z5600 u32 32) u103 103),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2734,(R Z6484 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z277 72),(R Z4256 u20 20),Z7499,(R u72 Z277 72)⟩,⟨Z1116,(R Z5161 u56 56),Z1116,Z1116⟩,⟨(R u45 Z2090 45),(R (R (R Z5728 u32 32) u56 56) u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2998 u124 124),(R Z6767 u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z504,(R Z4493 u48 48),Z7705,Z504⟩,⟨Z1344,(R Z5285 u103 103),Z1344,Z1344⟩,⟨(R (R Z2292 u100 100) u124 124),Z6002,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3373,(R (R Z6934 u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z589,(R Z4937 u20 20),Z589,Z589⟩,⟨(R u93 Z1485 93),(R Z5423 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z6248 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7189 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,(R Z4060 u20 20),(R (R Z7399 u80 80) u88 88),Z88⟩,⟨(R Z960 u20 20),(R Z5074 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1871,(R Z5636 u62 62),Z1871,Z1871⟩,⟨Z2778,(R Z6550 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R Z323 u8 8),Z4314,Z7539,(R Z323 u8 8)⟩,⟨Z1149,(R (R Z5197 u20 20) u32 32),Z1149,Z1149⟩,⟨Z2159,(R (R (R Z5763 u48 48) u100 100) u103 103),Z2159,Z2159⟩,⟨(R u60 Z3054 60),(R Z6788 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z529,(R (R Z4548 u32 32) u62 62),(R Z7750 u98 98),Z529⟩,⟨Z1370,(R (R Z5317 u20 20) u100 100),Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z6058,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3452,Z7025,Z3452,Z3452⟩⟩,⟨⟨(R Z616 u80 80),Z4967,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5466 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R (R Z6302 u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3647,Z7210,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4128 u20 20),(R (R Z7432 u80 80) u88 88),(R u65 Z128 65)⟩,⟨Z988,(R Z5097 u48 48),Z988,Z988⟩,⟨Z1954,(R (R Z5668 u56 56) u100 100),Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u127 127),Z6632,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4364 u62 62),(R Z7595 u98 98),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R Z1197 u88 88),(R Z5231 u56 56),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u35 Z2197 35),(R Z5803 u56 56),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6831,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z555,(R Z4666 u62 62),Z7818,Z555⟩,⟨Z1407,(R (R Z5355 u20 20) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2359 109),Z6120,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3491,(R Z7078 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z696,(R Z4987 u56 56),Z696,Z696⟩,⟨(R u29 Z1567 29),(R Z5524 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6369,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,⟨Z3708,(R Z7251 u98 98),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R Z7303 u80 80),(R u65 Z24 65)⟩,⟨(R (R (R Z803 u8 8) u32 32) u48 48),(R Z5015 u100 100),(R (R (R Z803 u8 8) u32 32) u48 48),(R (R (R Z803 u8 8) u32 32) u48 48)⟩,⟨Z1730,(R (R Z5564 u62 62) u103 103),Z1730,Z1730⟩,⟨(R (R Z2679 u100 100) u124 124),Z6444,(R (R Z2679 u100 100) u124 124),(R (R Z2679 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4196,(R Z7472 u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),(R (R Z5140 u32 32) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2031,(R (R Z5711 u32 32) u100 100),Z2031,Z2031⟩,⟨Z2942,Z6741,Z2942,Z2942⟩⟩,⟨⟨Z489,Z4434,(R Z7669 u88 88),Z489⟩,⟨Z1322,(R (R Z5264 u32 32) u56 56),Z1322,Z1322⟩,⟨(R u60 Z2252 60),(R Z5970 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3339,Z6870,Z3339,Z3339⟩⟩,⟨⟨Z575,Z4923,Z575,Z575⟩,⟨Z1453,(R (R (R Z5392 u20 20) u48 48) u103 103),Z1453,Z1453⟩,⟨(R Z2483 u80 80),(R Z6196 u98 98),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3566,(R Z7134 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7356 u98 98),(R u1 Z41 1)⟩,⟨Z923,(R Z5043 u56 56),Z923,Z923⟩,⟨(R u35 Z1824 35),(R (R Z5604 u32 32) u56 56),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2762,(R Z6496 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z286 72),(R Z4262 u20 20),(R Z7505 u88 88),(R u72 Z286 72)⟩,⟨Z1128,(R (R Z5170 u62 62) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R (R Z5734 u32 32) u56 56),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),Z6772,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z509,(R (R Z4516 u32 32) u100 100),Z7712,Z509⟩,⟨Z1352,(R (R Z5290 u62 62) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2299 45),Z6010,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩,⟨⟨Z594,(R (R Z4942 u20 20) u100 100),Z594,Z594⟩,⟨(R u93 Z1489 93),Z5436,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6262,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,(R Z7194 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z4070,(R Z7405 u80 80),(R u35 (R u1 Z92 1) 35)⟩,⟨Z969,(R (R Z5078 u20 20) u100 100),Z969,Z969⟩,⟨(R Z1920 u103 103),(R (R Z5645 u48 48) u62 62),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,(R Z6560 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z331 72),(R Z4330 u100 100),Z7543,(R u72 Z331 72)⟩,⟨Z1158,(R Z5202 u20 20),Z1158,Z1158⟩,⟨Z2166,(R (R Z5770 u56 56) u100 100),Z2166,Z2166⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6798,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z536,(R Z4568 u100 100),(R Z7756 u98 98),Z536⟩,⟨Z1381,(R (R Z5330 u20 20) u100 100),Z1381,Z1381⟩,⟨(R u109 Z2323 109),Z6074,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3458,(R Z7038 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4971 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R Z5473 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R Z6322 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3672,(R Z7227 u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4136,(R Z7440 u80 80),(R Z163 u8 8)⟩,⟨Z1023,(R Z5107 u103 103),Z1023,Z1023⟩,⟨(R Z1972 u98 98),(R Z5678 u62 62),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6656,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z429,(R Z4380 u32 32),Z7613,Z429⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5240,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u35 Z2209 35),(R (R Z5819 u56 56) u103 103),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6840 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R Z4688 u62 62),Z7828,Z559⟩,⟨Z1411,(R (R (R Z5363 u20 20) u32 32) u100 100),Z1411,Z1411⟩,⟨(R u109 Z2363 109),(R Z6130 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R Z7085 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z720 u80 80),Z4993,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),(R Z5530 u62 62),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6382,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,⟨Z3716,Z7269,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7310 u98 98),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5021 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1737 u33 33),(R (R Z5577 u48 48) u56 56),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2687 49),(R Z6462 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z244,(R Z4210 u32 32),(R Z7481 u80 80),Z244⟩,⟨Z1095,(R (R Z5144 u32 32) u56 56),Z1095,Z1095⟩,⟨Z2070,(R (R Z5717 u32 32) u103 103),Z2070,Z2070⟩,⟨Z2979,Z6753,Z2979,Z2979⟩⟩,⟨⟨Z496,(R Z4452 u48 48),(R Z7679 u88 88),Z496⟩,⟨Z1329,(R Z5270 u100 100),Z1329,Z1329⟩,⟨(R u60 Z2262 60),(R Z5982 u88 88),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨Z579,(R Z4927 u100 100),Z579,Z579⟩,⟨(R Z1462 u124 124),(R (R Z5399 u20 20) u56 56),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6212,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3572,Z7163,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,Z7375,(R u1 Z45 1)⟩,⟨Z932,(R (R Z5052 u56 56) u62 62),Z932,Z932⟩,⟨(R u35 Z1828 35),(R (R Z5612 u48 48) u100 100),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨Z291,(R (R Z4274 u20 20) u100 100),Z7514,Z291⟩,⟨Z1140,(R Z5179 u56 56),Z1140,Z1140⟩,⟨Z2136,(R (R Z5741 u32 32) u62 62),Z2136,Z2136⟩,⟨Z3045,Z6777,Z3045,Z3045⟩⟩,⟨⟨Z513,(R Z4530 u32 32),(R Z7741 u98 98),Z513⟩,⟨Z1356,(R Z5296 u62 62),Z1356,Z1356⟩,⟨(R u45 Z2306 45),Z6024,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3410,(R Z6979 u88 88),Z3410,Z3410⟩⟩,⟨⟨Z601,(R Z4955 u32 32),Z601,Z601⟩,⟨(R u93 Z1493 93),Z5448,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R Z7198 u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4082 u100 100),(R (R Z7411 u80 80) u88 88),(R u1 Z102 1)⟩,⟨Z979,(R (R Z5086 u20 20) u62 62),Z979,Z979⟩,⟨Z1937,(R Z5656 u32 32),Z1937,Z1937⟩,⟨Z2787,Z6604,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z380 72),(R Z4338 u103 103),Z7550,(R u72 Z380 72)⟩,⟨Z1174,Z5209,Z1174,Z1174⟩,⟨Z2181,(R (R Z5777 u62 62) u100 100),Z2181,Z2181⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6810,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z542,(R Z4590 u103 103),Z7797,Z542⟩,⟨Z1391,(R (R Z5338 u20 20) u62 62),Z1391,Z1391⟩,⟨(R u109 Z2328 109),Z6082,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3464,Z7064,Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4977 u62 62),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5489 u48 48),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6334 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3680,(R Z7235 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4148 u32 32),(R (R Z7446 u80 80) u98 98),(R (R Z167 u8 8) u20 20)⟩,⟨Z1030,(R Z5117 u100 100),Z1030,Z1030⟩,⟨(R Z1976 u98 98),(R (R Z5685 u62 62) u103 103),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2872,Z6666,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z447 65),Z4388,(R Z7641 u88 88),(R u65 Z447 65)⟩,⟨Z1254,(R Z5248 u100 100),Z1254,Z1254⟩,⟨Z2222,(R (R (R Z5830 u48 48) u62 62) u103 103),Z2222,Z2222⟩,⟨(R Z3208 u128 128),(R Z6844 u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z563,(R (R Z4704 u48 48) u62 62),Z7846,Z563⟩,⟨(R u60 Z1417 60),(R (R (R Z5368 u20 20) u32 32) u48 48),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2393 45),Z6146,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3506,Z7090,Z3506,Z3506⟩⟩,⟨⟨Z729,(R Z4998 u56 56),Z729,Z729⟩,⟨(R u93 Z1593 93),(R (R Z5537 u32 32) u48 48),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3724,Z7281,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R (R Z7295 u80 80) u88 88),(R u1 Z12 1)⟩,⟨(R Z771 u80 80),(R Z5005 u32 32),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5546 u48 48) u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6424,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4172 u48 48),(R Z7462 u80 80),(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),(R Z5127 u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u35 Z1989 35),(R Z5696 u62 62),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6682,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z471,(R Z4414 u62 62),(R (R Z7649 u88 88) u98 98),Z471⟩,⟨(R u93 Z1292 93),(R Z5254 u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2240 u99 99),(R (R Z5848 u56 56) u62 62),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨Z568,(R Z4911 u100 100),Z568,Z568⟩,⟨Z1441,(R (R Z5375 u20 20) u100 100),Z1441,Z1441⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6164,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3542,Z7103,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7330,(R u65 Z34 65)⟩,⟨Z901,(R Z5030 u103 103),Z901,Z901⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5593 u48 48),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2719 113),(R Z6474 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4240 u56 56),Z7493,(R Z270 u8 8)⟩,⟨Z1108,(R (R Z5153 u56 56) u100 100),Z1108,Z1108⟩,⟨Z2083,(R (R Z5725 u32 32) u103 103),Z2083,Z2083⟩,⟨(R Z2994 u124 124),(R Z6764 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z501,(R Z4482 u103 103),(R Z7693 u98 98),Z501⟩,⟨Z1337,(R Z5280 u48 48),Z1337,Z1337⟩,⟨Z2281,(R Z5992 u98 98),Z2281,Z2281⟩,⟨Z3366,Z6912,Z3366,Z3366⟩⟩,⟨⟨Z584,(R Z4932 u48 48),Z584,Z584⟩,⟨(R u29 Z1477 29),(R (R (R Z5410 u20 20) u48 48) u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6242,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3582,Z7181,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4052,Z7393,(R u65 Z67 65)⟩,⟨(R Z957 u20 20),(R Z5068 u48 48),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1833,(R (R Z5628 u56 56) u103 103),Z1833,Z1833⟩,⟨Z2774,(R Z6544 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z316,(R (R Z4296 u20 20) u48 48),(R Z7525 u98 98),Z316⟩,⟨(R Z1145 u88 88),(R Z5193 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2154,(R (R Z5757 u56 56) u100 100),Z2154,Z2154⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6785 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z524,(R (R Z4538 u32 32) u56 56),(R Z7746 u98 98),Z524⟩,⟨Z1362,(R (R Z5308 u56 56) u62 62),Z1362,Z1362⟩,⟨(R u109 Z2316 109),Z6046,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,Z7013,Z3433,Z3433⟩⟩,⟨⟨(R Z612 u80 80),(R Z4961 u48 48),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5460 u32 32) u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2523 49),(R Z6294 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u56 56),(R (R Z7429 u80 80) u88 88),(R u65 Z117 65)⟩,⟨Z984,(R Z5094 u103 103),Z984,Z984⟩,⟨Z1947,(R (R Z5664 u100 100) u103 103),Z1947,Z1947⟩,⟨(R Z2810 u56 56),Z6616,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4354 u56 56),(R Z7590 u98 98),(R (R u72 Z401 72) u80 80)⟩,⟨Z1193,(R Z5227 u103 103),Z1193,Z1193⟩,⟨(R Z2187 u98 98),(R (R Z5794 u62 62) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z3068 60),(R Z6826 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z548,(R (R Z4644 u62 62) u103 103),Z7806,Z548⟩,⟨Z1401,(R (R Z5350 u20 20) u62 62),Z1401,Z1401⟩,⟨(R u109 Z2356 109),(R Z6110 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3471,(R (R Z7072 u80 80) u98 98),Z3471,Z3471⟩⟩,⟨⟨Z693,Z4984,Z693,Z693⟩,⟨(R u29 Z1564 29),(R Z5516 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6350,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3690,Z7246,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7300 u80 80),(R u65 Z21 65)⟩,⟨Z776,(R (R Z5010 u32 32) u62 62),Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5555 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u124 124),Z6434,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z194,(R Z4190 u20 20),(R Z7469 u80 80),Z194⟩,⟨(R u29 Z1044 29),(R Z5133 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1996 35),(R (R Z5708 u32 32) u100 100),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u113 Z2928 113),Z6696,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z481,(R Z4428 u32 32),(R Z7665 u88 88),Z481⟩,⟨Z1307,(R Z5261 u32 32),Z1307,Z1307⟩,⟨(R u60 Z2245 60),Z5958,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3333,Z6863,Z3333,Z3333⟩⟩,⟨⟨Z572,(R Z4917 u56 56),Z572,Z572⟩,⟨Z1447,(R (R (R Z5380 u20 20) u62 62) u100 100),Z1447,Z1447⟩,⟨Z2466,(R Z6186 u88 88),Z2466,Z2466⟩,⟨Z3550,(R Z7130 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7351,(R u1 Z38 1)⟩,⟨Z920,(R Z5037 u48 48),Z920,Z920⟩,⟨(R u35 Z1821 35),(R Z5601 u32 32),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z6485 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z282,(R Z4258 u20 20),(R Z7501 u88 88),Z282⟩,⟨Z1119,(R Z5165 u103 103),Z1119,Z1119⟩,⟨(R u109 Z2110 109),(R (R (R Z5730 u32 32) u62 62) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,Z6768,Z2999,Z2999⟩⟩,⟨⟨Z506,(R Z4494 u48 48),Z7706,Z506⟩,⟨Z1347,(R Z5286 u103 103),Z1347,Z1347⟩,⟨(R (R Z2293 u100 100) u124 124),Z6004,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3375,(R Z6939 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z590,(R Z4938 u20 20),Z590,Z590⟩,⟨(R u93 Z1486 93),(R Z5426 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),Z6252,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R Z7190 u80 80) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4062,(R (R Z7401 u80 80) u98 98),(R u1 Z89 1)⟩,⟨Z962,(R Z5075 u20 20),Z962,Z962⟩,⟨(R u45 Z1873 45),(R Z5639 u56 56),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2780,(R Z6554 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R Z325 u8 8),Z4316,Z7540,(R Z325 u8 8)⟩,⟨Z1153,(R (R Z5198 u20 20) u100 100),Z1153,Z1153⟩,⟨Z2160,(R (R (R Z5764 u56 56) u100 100) u103 103),Z2160,Z2160⟩,⟨(R u60 Z3056 60),(R Z6789 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z531,(R Z4556 u100 100),(R Z7751 u98 98),Z531⟩,⟨Z1374,(R Z5318 u20 20),Z1374,Z1374⟩,⟨(R u109 Z2320 109),(R Z6062 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3454,Z7028,Z3454,Z3454⟩⟩,⟨⟨(R Z617 u80 80),(R Z4968 u32 32),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5468 u48 48) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R (R Z6310 u80 80) u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,Z7212,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4130,(R (R Z7434 u80 80) u98 98),(R Z139 u99 99)⟩,⟨Z1017,(R Z5098 u56 56),Z1017,Z1017⟩,⟨Z1960,(R (R Z5670 u62 62) u100 100),Z1960,Z1960⟩,⟨(R Z2835 u127 127),Z6644,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4370,Z7605,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨(R Z1198 u88 88),Z5235,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u35 Z2198 35),(R Z5805 u62 62),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨(R u60 Z3072 60),Z6832,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z556,(R Z4676 u48 48),Z7819,Z556⟩,⟨Z1408,(R Z5357 u20 20),Z1408,Z1408⟩,⟨(R u109 Z2360 109),(R Z6122 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,(R Z7080 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z714,(R Z4989 u62 62),Z714,Z714⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5526,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),Z6370,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R Z7254 u98 98),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R Z7305 u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5016 u48 48) u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u33 33),(R Z5567 u48 48),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2680 u100 100) u124 124),(R Z6452 u88 88),(R (R Z2680 u100 100) u124 124),(R (R Z2680 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4198,(R Z7475 u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),(R Z5141 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R (R Z5712 u32 32) u48 48) u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2946,Z6742,Z2946,Z2946⟩⟩,⟨⟨Z491,(R Z4438 u103 103),(R Z7670 u88 88),Z491⟩,⟨Z1323,(R (R Z5266 u32 32) u62 62),Z1323,Z1323⟩,⟨(R u60 Z2256 60),Z5974,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3341,Z6872,Z3341,Z3341⟩⟩,⟨⟨Z576,Z4924,Z576,Z576⟩,⟨Z1456,(R (R (R Z5393 u20 20) u56 56) u103 103),Z1456,Z1456⟩,⟨(R (R Z2484 u80 80) u128 128),Z6202,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3568,(R Z7135 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7360 u98 98),(R u1 Z42 1)⟩,⟨Z926,(R Z5045 u62 62),Z926,Z926⟩,⟨(R u35 Z1825 35),(R (R Z5606 u32 32) u62 62),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2763,Z6512,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z287 72),(R Z4266 u20 20),(R Z7506 u88 88),(R u72 Z287 72)⟩,⟨Z1131,(R Z5173 u48 48),Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R (R Z5736 u32 32) u62 62),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,Z6773,Z3015,Z3015⟩⟩,⟨⟨Z510,(R Z4520 u32 32),Z7716,Z510⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨(R u45 Z2301 45),Z6014,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,Z6954,Z3385,Z3385⟩⟩,⟨⟨Z595,(R (R Z4944 u20 20) u103 103),Z595,Z595⟩,⟨(R u93 Z1490 93),(R Z5438 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,(R Z7195 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4074,(R Z7406 u80 80),(R u1 Z99 1)⟩,⟨Z970,(R Z5081 u20 20),Z970,Z970⟩,⟨Z1924,(R (R Z5648 u56 56) u62 62),Z1924,Z1924⟩,⟨Z2784,(R Z6562 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z332 72),(R Z4332 u100 100),Z7544,(R u72 Z332 72)⟩,⟨Z1164,(R (R Z5203 u20 20) u48 48),Z1164,Z1164⟩,⟨Z2174,(R (R Z5772 u62 62) u100 100),Z2174,Z2174⟩,⟨(R u60 Z3060 60),Z6799,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z538,(R (R Z4572 u48 48) u100 100),(R Z7757 u98 98),Z538⟩,⟨Z1382,(R (R Z5332 u20 20) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2324 109),Z6076,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7039,Z3460,Z3460⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4973,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1530 93),(R Z5479 u62 62),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R Z6326 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3674,(R Z7230 u88 88),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4138,(R Z7441 u80 80),(R (R Z164 u8 8) u20 20)⟩,⟨Z1024,(R Z5110 u48 48),Z1024,Z1024⟩,⟨(R Z1973 u98 98),(R Z5681 u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6658,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4382 u100 100),Z7614,(R u65 Z434 65)⟩,⟨(R (R (R Z1225 u8 8) u32 32) u56 56),(R Z5242 u48 48),(R (R (R Z1225 u8 8) u32 32) u56 56),(R (R (R Z1225 u8 8) u32 32) u56 56)⟩,⟨Z2212,(R (R Z5821 u62 62) u103 103),Z2212,Z2212⟩,⟨(R Z3205 u128 128),(R Z6841 u98 98),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z560,(R (R Z4694 u48 48) u56 56),Z7830,Z560⟩,⟨Z1412,(R (R Z5364 u20 20) u32 32),Z1412,Z1412⟩,⟨(R u109 Z2364 109),(R Z6132 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3501,Z7087,Z3501,Z3501⟩⟩,⟨⟨(R Z721 u80 80),(R Z4994 u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5532 u32 32) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),Z6386,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3718,Z7270,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3811,Z7312,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u35 Z1770 35),(R (R Z5579 u48 48) u62 62),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 Z2688 49),(R Z6464 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,(R Z4212 u32 32),(R Z7484 u80 80),Z247⟩,⟨Z1096,(R (R Z5146 u32 32) u62 62),Z1096,Z1096⟩,⟨(R u72 Z2071 72),(R Z5719 u32 32),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2989,(R Z6754 u98 98),Z2989,Z2989⟩⟩,⟨⟨Z497,(R Z4454 u56 56),(R Z7680 u88 88),Z497⟩,⟨Z1330,(R Z5271 u100 100),Z1330,Z1330⟩,⟨(R Z2264 u48 48),(R Z5984 u88 88),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3355,(R Z6902 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z580,Z4928,Z580,Z580⟩,⟨(R Z1463 u124 124),(R (R Z5401 u20 20) u62 62),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2490 49),Z6214,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,Z7165,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,Z7377,(R u65 Z62 65)⟩,⟨Z933,Z5058,Z933,Z933⟩,⟨Z1829,(R (R Z5613 u56 56) u100 100),Z1829,Z1829⟩,⟨Z2770,Z6528,Z2770,Z2770⟩⟩,⟨⟨Z298,(R (R Z4276 u20 20) u100 100),Z7515,Z298⟩,⟨Z1141,(R Z5181 u62 62),Z1141,Z1141⟩,⟨Z2144,(R (R (R Z5743 u32 32) u48 48) u56 56),Z2144,Z2144⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6779 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z517,(R Z4532 u32 32),(R Z7742 u98 98),Z517⟩,⟨Z1357,(R Z5299 u56 56),Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),Z6030,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3413,(R Z6994 u98 98),Z3413,Z3413⟩⟩,⟨⟨Z605,(R Z4956 u100 100),Z605,Z605⟩,⟨(R u93 Z1494 93),(R Z5449 u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R Z7199 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R Z4090 u103 103),(R Z7416 u80 80),(R u35 (R u1 Z103 1) 35)⟩,⟨Z980,Z5088,Z980,Z980⟩,⟨Z1940,(R Z5657 u32 32),Z1940,Z1940⟩,⟨(R u63 Z2801 63),Z6606,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4340 u103 103),Z7559,(R u72 Z383 72)⟩,⟨Z1186,(R Z5212 u100 100),Z1186,Z1186⟩,⟨(R Z2183 u98 98),(R (R (R Z5779 u48 48) u56 56) u100 100),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6811,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z543,(R (R Z4632 u48 48) u103 103),Z7798,Z543⟩,⟨Z1394,(R (R Z5341 u20 20) u32 32),Z1394,Z1394⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨Z3465,Z7066,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4980 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R Z5495 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R Z6336 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3682,Z7240,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4150 u100 100),(R (R Z7447 u80 80) u98 98),(R u72 Z172 72)⟩,⟨Z1031,Z5118,Z1031,Z1031⟩,⟨(R u35 Z1978 35),(R Z5688 u48 48),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2878,Z6668,Z2878,Z2878⟩⟩,⟨⟨Z455,(R Z4390 u103 103),(R (R Z7644 u88 88) u98 98),Z455⟩,⟨(R u29 Z1255 29),(R Z5250 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,(R (R (R Z5833 u56 56) u62 62) u103 103),Z2225,Z2225⟩,⟨Z3209,(R Z6845 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z564,(R (R Z4716 u56 56) u62 62),Z564,Z564⟩,⟨(R u60 Z1423 60),(R (R (R Z5369 u20 20) u32 32) u56 56),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6148,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3527,Z7091,Z3527,Z3527⟩⟩,⟨⟨Z747,(R Z5000 u62 62),Z747,Z747⟩,⟨(R Z1604 u127 127),(R (R Z5538 u32 32) u56 56),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2614 113),(R Z6410 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3729,Z7285,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33124 ok33124)
